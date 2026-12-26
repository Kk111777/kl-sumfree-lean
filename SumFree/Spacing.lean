import SumFree.PairCount
import ErdosLean.DuffinSchaeffer.Parts.PairSum

/-!
A uniform thin-scale bound for pairs of reduced fractions.

We apply the Duffin–Schaeffer pair sum at radius 1/J, with J the number of
centres. Shrinking this radius by a factor t² costs at most 3t in the
Euler product. For that comparison only the spacing of odd primes is needed.
-/
noncomputable section
open Finset DuffinSchaeffer
open scoped Classical
namespace KLS

namespace Spacing

private lemma reduced_card (q : ℕ) : (reduced q).card = q.totient := by
  unfold reduced
  rw [card_image_of_injOn, Nat.totient_eq_card_coprime]
  · congr 1
    ext i
    simp only [mem_filter, Nat.coprime_comm (m:=i) (n:=q)]
  · exact fun _ hi _ hj he =>
      pt_eq (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1) he

private lemma centers_count (s : Finset ℕ) (hs : ∀ q ∈ s, 0 < q) :
    (centers s).card = ∑ q ∈ s, q.totient := by
  have hp : (s : Set ℕ).PairwiseDisjoint reduced := by
    intro q hq r hr hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hne (((mem_reduced (hs q hq)).mp hx).symm.trans ((mem_reduced (hs r hr)).mp hy))
  rw [centers, card_biUnion hp]
  exact sum_congr rfl fun q _ => reduced_card q

/-- The next smaller odd factor is at most a − 2, and
(a − 2)(1 + 1/a)² ≤ a. The factor 4 deals with the singleton case. -/
private lemma odd_window (x : ℝ) (hx : 0 < x) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p % 2 = 1 ∧ x < (p : ℝ)) :
    ∀ y : ℝ, x ≤ y → (∀ p ∈ s, (p : ℝ) ≤ y) →
      x * (∏ p ∈ s, (1 + 1 / (p : ℝ))) ^ 2 ≤ 4 * y := by
  induction s using Finset.induction_on_max with
  | empty =>
    intro y hxy _
    simp only [prod_empty, one_pow, mul_one]
    linarith
  | insert a s hlt ih =>
    intro y hxy hsy
    obtain ⟨haodd,hxa⟩ := hs a (mem_insert_self _ _)
    have hay := hsy a (mem_insert_self _ _)
    have ha1 : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
    have ha0 : (0:ℝ) < a := by linarith
    have hmem : a ∉ s := fun h => (hlt _ h).false
    rw [prod_insert hmem, mul_pow, mul_comm ((1 + 1 / (a:ℝ)) ^ 2), ← mul_assoc]
    rcases s.eq_empty_or_nonempty with rfl|hne
    · simp only [prod_empty, one_pow, mul_one]
      have ha : 1 / (a:ℝ) ≤ 1 := (div_le_one ha0).mpr ha1
      have hb : (1 + 1 / (a:ℝ)) ^ 2 ≤ 4 := by
        calc (1 + 1 / (a:ℝ)) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) _
             _ = 4 := by norm_num
      exact (mul_le_mul_of_nonneg_left hb hx.le).trans (by linarith)
    have hs' : ∀ p ∈ s, p % 2 = 1 ∧ x < (p:ℝ) := fun p hp =>
      hs p (mem_insert_of_mem hp)
    have hsep : ∀ p ∈ s, (p:ℝ) ≤ (a:ℝ) - 2 := by
      intro p hp
      have := (hs' _ hp).1
      have := hlt _ hp
      rw [le_sub_iff_add_le]
      exact_mod_cast (show p + 2 ≤ a by omega)
    obtain ⟨p,hp⟩ := hne
    have hprev := ih hs' ((a:ℝ) - 2) ((hs' p hp).2.le.trans (hsep _ hp)) hsep
    refine (mul_le_mul_of_nonneg_right hprev (sq_nonneg _)).trans ?_
    calc 4 * ((a:ℝ) - 2) * (1 + 1 / a) ^ 2 ≤ 4 * a := by
            field_simp
            linarith
         _ ≤ 4 * y := by linarith

/-- The prime 2 adds at most a factor 3/2 after taking square roots. -/
private lemma prime_window (x t : ℝ) (hx : 0 < x) (ht : 1 ≤ t) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ x < (p : ℝ) ∧ (p:ℝ) ≤ t^2*x) :
    ∏ p ∈ s, (1 + 1 / (p : ℝ)) ≤ 3*t := by
  have hx' : x ≤ t^2*x := le_mul_of_one_le_left hx.le (one_le_pow₀ ht)
  have h := odd_window x hx (s.erase 2) (by
    intro p hp
    obtain ⟨hne,hp'⟩ := mem_erase.mp hp
    exact ⟨(hs p hp').1.eq_two_or_odd.resolve_left hne, (hs p hp').2.1⟩)
    (t^2*x) hx' (fun p hp => (hs p (mem_of_mem_erase hp)).2.2)
  have hle : ∏ p ∈ s.erase 2, (1 + 1 / (p : ℝ)) ≤ 2*t := by
    apply le_of_sq_le_sq _ (by linarith)
    apply le_of_mul_le_mul_left _ hx
    exact h.trans_eq (by ring)
  by_cases h2 : 2 ∈ s
  · rw [← mul_prod_erase s _ h2]
    norm_num at hle ⊢
    linarith
  rw [erase_eq_of_notMem h2] at hle
  linarith

private lemma compare_product (x t : ℝ) (hx : 0 < x) (ht : 1 ≤ t) (m : ℕ) :
    ∏ p ∈ m.primeFactors.filter (fun p : ℕ => x < (p:ℝ)), (1 + 1 / (p : ℝ)) ≤
      3*t * ∏ p ∈ m.primeFactors.filter (fun p : ℕ => t^2*x < (p:ℝ)), (1 + 1 / (p : ℝ)) := by
  let S := m.primeFactors.filter (fun p : ℕ => x < (p:ℝ))
  let T := m.primeFactors.filter (fun p : ℕ => t^2*x < (p:ℝ))
  have hsub : T ⊆ S := by
    intro p hp
    obtain ⟨hm,hp'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hm, lt_of_le_of_lt (le_mul_of_one_le_left hx.le (one_le_pow₀ ht)) hp'⟩
  have hgap : ∀ p ∈ S \ T, p.Prime ∧ x < (p:ℝ) ∧ (p:ℝ) ≤ t^2*x := by
    intro p hp
    obtain ⟨hS,hT⟩ := mem_sdiff.mp hp
    obtain ⟨h,hx'⟩ := mem_filter.mp hS
    exact ⟨Nat.prime_of_mem_primeFactors h, hx', le_of_not_gt fun e => hT (mem_filter.mpr ⟨h,e⟩)⟩
  rw [← prod_sdiff hsub]
  exact mul_le_mul_of_nonneg_right (prime_window x t hx ht _ hgap) (prod_nonneg fun _ _ => by positivity)

private lemma pfac_change {q r : ℕ} (hq : 0 < q) (hr : 0 < r)
    {t J : ℝ} (ht : 1 < t) (hJ : 0 < J) :
    Pfac (fun n : ℕ => (n:ℝ) * ((1/t^2)/J)) q r ≤
      3*t * Pfac (fun n : ℕ => (n:ℝ) * (1/J)) q r := by
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hg := Nat.gcd_pos_of_pos_left r hq
  let x := Mqr (fun n : ℕ => (n:ℝ)*((1/t^2)/J)) q r / Nat.gcd q r
  have hx : 0 < x := by unfold x Mqr; positivity
  have he : Mqr (fun n : ℕ => (n:ℝ)*(1/J)) q r / Nat.gcd q r = t^2*x := by
    unfold x Mqr
    rw [← mul_div_assoc, mul_max_of_nonneg _ _ (sq_nonneg t)]
    congr 2 <;> field_simp
  unfold Pfac
  rw [he]
  exact compare_product x t hx ht.le _

/-- The normalized weights φ(q) / J have total mass one.  Including q = r
adds at most one to the pair sum, since the Euler product is then empty. -/
private theorem normalized_pair_sum :
    ∃ B : ℝ, 0 < B ∧ ∀ s : Finset ℕ, (∀ q ∈ s, 0 < q) → ∀ J : ℝ, 0 < J →
    (∑ q ∈ s, (q.totient : ℝ)) = J →
    ∑ q ∈ s, ∑ r ∈ s, ((q.totient:ℝ)/J) * ((r.totient:ℝ)/J) *
      Pfac (fun n => (n:ℝ) * (1/J)) q r ≤ B := by
  obtain ⟨B,hB,hpair⟩ := pair_sum_bound
  refine ⟨B+1, by linarith, ?_⟩
  intro s hs J hJ hsum
  let I := Icc 1 (s.sup id)
  have hsI : s ⊆ I := by
    intro q hq
    exact mem_Icc.mpr ⟨hs q hq, le_sup (f:=id) hq⟩
  let ψ := fun n : ℕ => if n ∈ s then (n:ℝ)*(1/J) else 0
  have hψ : ∀ q, 0 ≤ ψ q := by intro q; unfold ψ; split <;> positivity
  have hw : ∀ q ∈ s, weight ψ q = (q.totient:ℝ) / J := by
    intro q hq
    have hq0 := hs q hq
    simp only [weight, ψ, hq, ite_true]
    field_simp
  have hmass : ∑ q ∈ I, weight ψ q = 1 := by
    rw [← sum_subset hsI (f:=weight ψ) (by intro q _ hn; simp [weight, ψ, hn])]
    rw [sum_congr rfl hw, ← Finset.sum_div, hsum, div_self hJ.ne']
  let W := fun q r => weight ψ q * weight ψ r * Pfac ψ q r
  have hW : ∀ q r, 0 ≤ W q r := by
    intro q r
    have h₁ := hψ q
    have h₂ := hψ r
    have hp : 0 ≤ Pfac ψ q r := prod_nonneg fun _ _ => by positivity
    unfold W weight
    positivity
  have hoff := hpair ψ hψ 1 (s.sup id) le_rfl (by change ∑ q ∈ I, weight ψ q ≤ 2; linarith)
  calc
    _ = ∑ q ∈ s, ∑ r ∈ s, W q r := by
      refine sum_congr rfl fun q hq => sum_congr rfl fun r hr => ?_
      unfold W
      rw [hw q hq, hw r hr]
      have hm : Mqr ψ q r = Mqr (fun n => (n:ℝ) * (1/J)) q r := by
        simp only [Mqr, ψ, hq, hr, ite_true]
      unfold Pfac
      rw [hm]
    _ ≤ ∑ q ∈ I, ∑ r ∈ I, W q r := by
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsI
        (f:=fun q => ∑ r ∈ I, W q r) (fun q _ _ => sum_nonneg fun r _ => hW q r))
      exact sum_le_sum fun q _ => sum_le_sum_of_subset_of_nonneg hsI fun r _ _ => hW q r
    _ ≤ ∑ q ∈ I, ∑ r ∈ I, ((if q = r then 0 else W q r) + weight ψ q * weight ψ r) := by
      refine sum_le_sum fun q hq => sum_le_sum fun r _ => ?_
      split
      next h =>
        subst r
        have hq0 : 0 < q := (mem_Icc.mp hq).1
        simp [W, Pfac, coprimePart, Nat.div_self hq0]
      next _ =>
        apply le_add_of_nonneg_right
        have h₁ := hψ q
        have h₂ := hψ r
        unfold weight
        positivity
    _ ≤ B + 1 := by
      simp only [sum_add_distrib]
      apply add_le_add hoff
      rw [← sum_mul_sum, hmass]
      norm_num

private def nearRow (R : ℝ) (q r : ℕ) : Finset (𝕋 × 𝕋) :=
  (reduced q ×ˢ reduced r).filter fun z => 0 < dist z.1 z.2 ∧ dist z.1 z.2 < R

private lemma count_rows (s : Finset ℕ) (R : ℝ) :
    ((closePairs (centers s) R).card : ℝ) ≤
    ∑ q ∈ s, ∑ r ∈ s, ((nearRow R q r).card : ℝ) := by
  let F := fun z : ℕ × ℕ => nearRow R z.1 z.2
  have hsub : closePairs (centers s) R ⊆ (s ×ˢ s).biUnion F := by
    rintro ⟨x,y⟩ h
    obtain ⟨hxy,hd⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨q,hq,hx'⟩ := mem_biUnion.mp hx
    obtain ⟨r,hr,hy'⟩ := mem_biUnion.mp hy
    exact mem_biUnion.mpr ⟨(q,r),mem_product.mpr ⟨hq,hr⟩,
      mem_filter.mpr ⟨mem_product.mpr ⟨hx',hy'⟩,hd⟩⟩
  have hc := (card_le_card hsub).trans card_biUnion_le
  rw [sum_product] at hc
  exact_mod_cast hc

private theorem scale_bound :
    ∃ E : ℝ, 0 < E ∧ ∀ t : ℝ, 1 < t →
    ∀ s : Finset ℕ, (∀ n ∈ s, 0 < n) → (centers s).Nonempty →
      ((closePairs (centers s) ((1/t^2)/(centers s).card)).card : ℝ)
        ≤ E / t * (centers s).card := by
  obtain ⟨C,hC,hrow⟩ := row_pair_bound
  obtain ⟨B,hB,hpair⟩ := normalized_pair_sum
  refine ⟨3*C*B, by positivity, ?_⟩
  intro t ht s hs hne
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  let J := ((centers s).card:ℝ)
  have hJ : 0 < J := by unfold J; exact_mod_cast card_pos.mpr hne
  have hmass : ∑ q ∈ s, (q.totient:ℝ) = J := by
    unfold J
    exact_mod_cast (centers_count s hs).symm
  have H := hpair s hs J hJ hmass
  let R := (1/t^2)/J
  have hR : 0 < R := by unfold R; positivity
  let K := 3 * C * J / t
  have hK : 0 < K := by unfold K; positivity
  let W := fun q r : ℕ => ((q.totient:ℝ)/J) * ((r.totient:ℝ)/J) *
      Pfac (fun n => (n:ℝ) * (1/J)) q r
  have hpoint : ∀ q ∈ s, ∀ r ∈ s, ((nearRow R q r).card:ℝ) ≤ K * W q r := by
    intro q hq r hr
    refine (hrow q r (hs q hq) (hs r hr) R hR).trans ?_
    have hpf := pfac_change (hs q hq) (hs r hr) ht hJ
    refine (mul_le_mul_of_nonneg_left hpf
      (show 0 ≤ C * R * (q.totient:ℝ) * r.totient by positivity)).trans ?_
    unfold K W R
    apply le_of_eq
    field_simp
  calc
    _ ≤ ∑ q ∈ s, ∑ r ∈ s, ((nearRow R q r).card : ℝ) := count_rows s R
    _ ≤ ∑ q ∈ s, ∑ r ∈ s, K * W q r :=
      sum_le_sum fun q hq => sum_le_sum fun r hr => hpoint q hq r hr
    _ = K * ∑ q ∈ s, ∑ r ∈ s, W q r := by simp only [mul_sum]
    _ ≤ K * B := mul_le_mul_of_nonneg_left H hK.le
    _ = 3*C*B / t * J := by unfold K; ring

end Spacing

open Spacing

/-- Quantitative spacing for all positive denominators, including 1.
For J reduced fractions there are O(√δ J) ordered pairs of distinct
points within distance δ/J. This is the closed-radius form of the estimate
in Han–Zhong, arXiv:2611.38923, Lemma 3.3. -/
theorem han_zhong_spacing :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1/4 →
    ∀ s : Finset ℕ, (∀ n ∈ s, 0 < n) → (centers s).Nonempty →
      (((centers s ×ˢ centers s).filter fun z =>
        0 < dist z.1 z.2 ∧ dist z.1 z.2 ≤ δ / (centers s).card).card : ℝ) ≤
        C * Real.sqrt δ * (centers s).card := by
  obtain ⟨E,hE,hbound⟩ := scale_bound
  refine ⟨2*E, by positivity, ?_⟩
  intro δ hδ hδ' s hs hne
  let t := 1 / (2 * Real.sqrt δ)
  have ht : 1 < t := by
    unfold t
    rw [one_lt_div (by positivity)]
    nlinarith [Real.sq_sqrt hδ.le, Real.sqrt_pos.mpr hδ]
  have hrad : δ < 1 / t^2 := by
    unfold t
    rw [div_pow, one_pow, one_div_div, div_one, mul_pow, Real.sq_sqrt hδ.le]
    linarith
  have hJ : (0:ℝ) < (centers s).card := by exact_mod_cast card_pos.mpr hne
  refine le_trans ?_ ((hbound t ht s hs hne).trans_eq ?_)
  · apply Nat.cast_le.mpr
    apply card_le_card
    intro z hz
    obtain ⟨hm,hpos,hnear⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hm,hpos,hnear.trans_lt (div_lt_div_of_pos_right hrad hJ)⟩
  · unfold t
    rw [div_div_eq_mul_div, div_one]
    ring

theorem sparse_pairs : SparsePairs := by
  obtain ⟨E,hE,hbound⟩ := scale_bound
  intro ε hε
  let t := 1 + E / ε
  have ht : 1 < t := lt_add_of_pos_right _ (by positivity)
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have ht' : E ≤ ε*t := by
    unfold t
    rw [mul_add, mul_one, mul_div_cancel₀ _ hε.ne']
    linarith
  refine ⟨1/t^2, by positivity, (div_lt_one (by positivity)).mpr (by nlinarith), ?_⟩
  intro s hs hne
  exact (hbound t ht s hs hne).trans
    (mul_le_mul_of_nonneg_right ((div_le_iff₀ ht0).mpr ht') (Nat.cast_nonneg _))

end KLS
