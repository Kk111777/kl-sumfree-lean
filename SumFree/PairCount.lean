/-
Adapted from ErdosLean/DuffinSchaeffer/Parts/Overlap.lean in erdos-lean.
Copyright 2026 HongJin HE. Licensed under the Apache License, Version 2.0.
Source revision efede9693a3192e324bc092e5510f16a2aff1804.
Changes: count distinct rational points directly at radius R, allowing equal
denominators. Exclude zero displacement before summing over congruences.
-/
import SumFree.Interfaces
import ErdosLean.DuffinSchaeffer.Parts.Overlap

/-! An off-diagonal count for two rows of reduced fractions on the circle. -/
noncomputable section
open Finset DuffinSchaeffer
open scoped Classical
namespace KLS

/-- The strict lower bound on the distance removes coincident points,
including when the two denominators agree. -/
theorem row_pair_bound : ∃ C : ℝ, 0 < C ∧ ∀ q r : ℕ, 0 < q → 0 < r → ∀ R : ℝ, 0 < R →
    (((reduced q ×ˢ reduced r).filter fun z => 0 < dist z.1 z.2 ∧ dist z.1 z.2 < R).card : ℝ) ≤
    C * R * (Nat.totient q : ℝ) * Nat.totient r * Pfac (fun n => (n : ℝ) * R) q r := by
  obtain ⟨Cs, hCs, hsieve⟩ := sieve_weighted_coprime
  refine ⟨4 * Cs, by positivity, ?_⟩
  intro q r hq hr R hR
  -- basic arithmetic
  have hg : 0 < Nat.gcd q r := Nat.gcd_pos_of_pos_left r hq
  have hq' : 0 < q / Nat.gcd q r :=
    Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_left q r)) hg
  have hr' : 0 < r / Nat.gcd q r :=
    Nat.div_pos (Nat.le_of_dvd hr (Nat.gcd_dvd_right q r)) hg
  have hm : 0 < coprimePart q r := Nat.mul_pos hq' hr'
  have hgR : (0:ℝ) < Nat.gcd q r := by exact_mod_cast hg
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hrR : (0:ℝ) < r := by exact_mod_cast hr
  have hLpos : (0:ℝ) < Nat.lcm q r := by exact_mod_cast Nat.lcm_pos hq hr
  have hLR : (Nat.lcm q r : ℝ) = q * r / Nat.gcd q r := by
    have h3 : ((Nat.gcd q r : ℕ) : ℝ) * (Nat.lcm q r : ℝ) = q * r := by
      exact_mod_cast Nat.gcd_mul_lcm q r
    rw [eq_div_iff hgR.ne', mul_comm]; exact h3
  have hφm : (0:ℝ) < Nat.totient (coprimePart q r) := by exact_mod_cast Nat.totient_pos.2 hm
  set H : ℝ := R * (Nat.lcm q r : ℝ) with hH
  set N : ℕ := ⌊H⌋₊ with hN
  set K : ℝ := (Nat.gcd q r : ℝ) * ((Nat.totient q : ℝ) / q) * ((Nat.totient r : ℝ) / r) *
    ((coprimePart q r : ℝ) / Nat.totient (coprimePart q r)) with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hH0 : 0 ≤ H := mul_nonneg hR.le hLpos.le
  set P := (range q ×ˢ range r).filter (fun ab : ℕ × ℕ =>
    ab.1.Coprime q ∧ ab.2.Coprime r ∧
    0 < dist (pt q ab.1) (pt r ab.2) ∧ dist (pt q ab.1) (pt r ab.2) < R) with hP
  -- Relate points on the circle to their representatives.
  have step1 : (((reduced q ×ˢ reduced r).filter fun z =>
      0 < dist z.1 z.2 ∧ dist z.1 z.2 < R).card : ℝ) ≤ P.card := by
    let f := fun ab : ℕ × ℕ => (pt q ab.1, pt r ab.2)
    have hs : ((reduced q ×ˢ reduced r).filter fun z =>
        0 < dist z.1 z.2 ∧ dist z.1 z.2 < R) ⊆ P.image f := by
      rintro ⟨x, y⟩ hxy
      obtain ⟨hmxy, hpos, hlt⟩ := mem_filter.mp hxy
      obtain ⟨hx,hy⟩ := mem_product.mp hmxy
      obtain ⟨a,ha,ha'⟩ := mem_image.mp hx
      obtain ⟨b,hb,hb'⟩ := mem_image.mp hy
      change pt q a = x at ha'
      change pt r b = y at hb'
      subst x y
      obtain ⟨ha₁,ha₂⟩ := mem_filter.mp ha
      obtain ⟨hb₁,hb₂⟩ := mem_filter.mp hb
      exact mem_image.mpr ⟨(a,b), mem_filter.mpr
        ⟨mem_product.mpr ⟨ha₁,hb₁⟩,ha₂,hb₂,hpos,hlt⟩,rfl⟩
    exact_mod_cast (card_le_card hs).trans card_image_le
  -- Step 2: counting via `h = a r' - b q' (mod lcm)`
  set F : ℕ × Bool → Finset (ℕ × ℕ) := fun ns =>
    ((range q) ×ˢ (range r)).filter (fun ab : ℕ × ℕ =>
        Nat.Coprime ab.1 q ∧ Nat.Coprime ab.2 r ∧
        (ab.1 : ℤ) * ((r / Nat.gcd q r : ℕ) : ℤ) - (ab.2 : ℤ) * ((q / Nat.gcd q r : ℕ) : ℤ) ≡
          (if ns.2 then (ns.1 : ℤ) else -(ns.1 : ℤ)) [ZMOD (Nat.lcm q r : ℤ)]) with hF
  have hsub : P ⊆ (Icc 1 N ×ˢ (univ : Finset Bool)).biUnion F := by
    rintro ⟨a, b⟩ hab
    rw [hP, mem_filter] at hab
    obtain ⟨hab0, hc1, hc2, hd0, hd⟩ := hab
    simp only [pt] at hc1 hc2 hd0 hd
    set x : ℤ := (a : ℤ) * ((r / Nat.gcd q r : ℕ) : ℤ) - (b : ℤ) * ((q / Nat.gcd q r : ℕ) : ℤ)
      with hx
    have ht : (a : ℝ) / q - b / r = (x : ℝ) / (Nat.lcm q r : ℝ) := ovl_arith q r a b hq hr
    have hnorm : dist (((a : ℝ) / q : ℝ) : UnitAddCircle) (((b : ℝ) / r : ℝ) : UnitAddCircle) =
        |((a : ℝ) / q - b / r) - round ((a : ℝ) / q - b / r)| := by
      rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
    set k := round ((a : ℝ) / q - b / r) with hk
    set z : ℤ := x - k * (Nat.lcm q r : ℤ) with hz
    have hzR : (z : ℝ) = ((a : ℝ) / q - b / r - k) * Nat.lcm q r := by
      rw [hz]
      push_cast
      rw [ht]
      field_simp
    have habs : |(z : ℝ)| < H := by
      rw [hzR, abs_mul, abs_of_pos hLpos]
      rw [hnorm] at hd
      exact mul_lt_mul_of_pos_right hd hLpos
    have hnpos : 1 ≤ z.natAbs := by
      rw [hnorm] at hd0
      have hzpos : 0 < |(z : ℝ)| := by
        rw [hzR, abs_mul, abs_of_pos hLpos]
        exact mul_pos hd0 hLpos
      have hz0 : z ≠ 0 := by intro e; simp [e] at hzpos
      omega
    have hnN : z.natAbs ≤ N := by
      apply Nat.le_floor
      have : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      rw [this]
      exact habs.le
    have hmod : x ≡ z [ZMOD (Nat.lcm q r : ℤ)] :=
      Int.modEq_iff_dvd.2 ⟨-k, by rw [hz]; ring⟩
    rw [mem_biUnion]
    by_cases h0 : 0 ≤ z
    · refine ⟨(z.natAbs, true), mem_product.2 ⟨mem_Icc.mpr ⟨hnpos,hnN⟩, mem_univ _⟩, ?_⟩
      rw [hF, mem_filter]
      refine ⟨hab0, hc1, hc2, ?_⟩
      have : ((z.natAbs : ℕ) : ℤ) = z := Int.natAbs_of_nonneg h0
      simp only [ite_true, this]
      exact hmod
    · refine ⟨(z.natAbs, false), mem_product.2 ⟨mem_Icc.mpr ⟨hnpos,hnN⟩, mem_univ _⟩, ?_⟩
      rw [hF, mem_filter]
      refine ⟨hab0, hc1, hc2, ?_⟩
      have : -((z.natAbs : ℕ) : ℤ) = z := by
        rw [Int.natCast_natAbs, abs_of_neg (not_le.1 h0), neg_neg]
      simp only [Bool.false_eq_true, ite_false, this]
      exact hmod
  set Bf : ℕ → ℝ := fun n => (if Nat.gcd n (coprimePart q r) = 1 then 1 else 0) *
      (K * ((Nat.gcd n (Nat.gcd q r) : ℝ) / Nat.totient (Nat.gcd n (Nat.gcd q r)))) with hBf
  have hBn : ∀ (n : ℕ) (s : Bool), ((F (n, s)).card : ℝ) ≤ Bf n := by
    intro n s
    have := card_unit_pairs_le q r hq hr (if s then (n : ℤ) else -(n : ℤ))
    have e1 : Int.gcd (if s then (n : ℤ) else -(n : ℤ)) ((coprimePart q r : ℕ) : ℤ) =
        Nat.gcd n (coprimePart q r) := by cases s <;> simp
    have e2 : Int.gcd (if s then (n : ℤ) else -(n : ℤ)) ((Nat.gcd q r : ℕ) : ℤ) =
        Nat.gcd n (Nat.gcd q r) := by cases s <;> simp
    rw [e1, e2] at this
    exact this
  have step2 : (P.card : ℝ) ≤ ∑ n ∈ Icc 1 N, 2 * Bf n := by
    calc (P.card : ℝ) ≤ (((Icc 1 N ×ˢ (univ : Finset Bool)).biUnion F).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ ∑ ns ∈ Icc 1 N ×ˢ (univ : Finset Bool), ((F ns).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ = ∑ n ∈ Icc 1 N, ∑ s ∈ (univ : Finset Bool), ((F (n, s)).card : ℝ) :=
          sum_product _ _ _
      _ ≤ ∑ n ∈ Icc 1 N, ∑ _s ∈ (univ : Finset Bool), Bf n :=
          sum_le_sum fun n _ => sum_le_sum fun s _ => hBn n s
      _ = ∑ n ∈ Icc 1 N, 2 * Bf n := by
          refine sum_congr rfl fun n _ => ?_
          rw [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]
          norm_num
  -- Step 3: reduce to the sieve sum over `1 ≤ n ≤ N`
  set S := ∑ h ∈ (Icc 1 ⌊H⌋₊).filter (fun h => Nat.Coprime h (coprimePart q r)),
    ((Nat.gcd h (Nat.gcd q r) : ℝ) / Nat.totient (Nat.gcd h (Nat.gcd q r))) with hS
  have step3 : ∑ n ∈ Icc 1 N, 2 * Bf n = 2 * K * S := by
    rw [hS, sum_filter, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    simp only [hBf, Nat.Coprime]
    split_ifs <;> ring
  -- Step 4: the sieve
  have hPi0 : 0 ≤ ∏ p ∈ (coprimePart q r).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ H),
      (1 - (1 : ℝ) / p) := prod_nonneg fun p hp => by
    have : (1:ℝ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).one_lt.le
    rw [sub_nonneg, div_le_one (by linarith)]
    exact this
  have step4 : S ≤ Cs * H * ∏ p ∈ (coprimePart q r).primeFactors.filter
      (fun p : ℕ => (p : ℝ) ≤ H), (1 - (1 : ℝ) / p) := by
    by_cases h1 : 1 ≤ H
    · exact hsieve _ _ H hm hg h1
    · have hN0 : ⌊H⌋₊ = 0 := Nat.floor_eq_zero.2 (not_le.1 h1)
      rw [hS, hN0, Finset.Icc_eq_empty (by norm_num), filter_empty, sum_empty]
      exact mul_nonneg (mul_nonneg hCs.le hH0) hPi0
  -- The sieve threshold agrees exactly with the cutoff in Pfac.
  let ψ := fun n : ℕ => (n : ℝ) * R
  have hX : Mqr ψ q r / Nat.gcd q r = H := by
    simp only [Mqr, ψ, hH, hLR]
    rw [show (r : ℝ) * (q * R) = q * (r * R) by ring, max_self]
    ring
  have hE := ovl_euler (coprimePart q r) hm (Mqr ψ q r / Nat.gcd q r) H hX.le
  set Pi1 := ∏ p ∈ (coprimePart q r).primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ H),
      (1 - (1 : ℝ) / p)
  have hid : K * H =
      R * (Nat.totient q : ℝ) * Nat.totient r *
        ((coprimePart q r : ℝ) / Nat.totient (coprimePart q r)) := by
    rw [hK, hH, hLR]
    field_simp
  refine step1.trans ?_
  calc (P.card : ℝ) ≤ 2 * K * S := step2.trans_eq step3
    _ ≤ 2 * K * (Cs * H * Pi1) := mul_le_mul_of_nonneg_left step4 (by positivity)
    _ = 2 * Cs * (K * H) * Pi1 := by ring
    _ = 2 * Cs * R * (Nat.totient q : ℝ) * Nat.totient r *
        ((coprimePart q r : ℝ) / Nat.totient (coprimePart q r) * Pi1) := by rw [hid]; ring
    _ ≤ 2 * Cs * R * (Nat.totient q : ℝ) * Nat.totient r * (2 * Pfac ψ q r) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ = 4 * Cs * R * (Nat.totient q : ℝ) * Nat.totient r * Pfac ψ q r := by ring

end KLS
