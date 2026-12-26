import SumFree.Interfaces

/-!
# Reflection at an auxiliary prime

For a rational arc with endpoints L, R, choose p acting as negation on both.
Both arcs use left-closed, right-open representatives. The reflected maximum
is controlled by a single small displacement for the whole finite family.
-/
noncomputable section
open Finset Filter MeasureTheory
open scoped Topology Classical
namespace KLS.Reflection

variable {D p : ℕ} {L R : 𝕋} {A : Finset ℕ}

/-- Dirichlet's theorem applied to the class of -1. -/
theorem prime_exists (hD : 0 < D) : ∃ p : ℕ, p.Prime ∧ D ∣ p + 1 := by
  have hc : (D - 1).Coprime D := by
    rw [Nat.coprime_comm, Nat.coprime_self_sub_right hD]
    exact Nat.coprime_one_right _
  obtain ⟨p, _, hp, he⟩ := Nat.forall_exists_prime_gt_and_modEq 0 hD.ne' hc
  refine ⟨p, hp, Nat.modEq_zero_iff_dvd.mp ?_⟩
  simpa [Nat.sub_add_cancel hD, Nat.ModEq] using he.add_right 1

lemma reflect (hd : D ∣ p+1) (h : D • L = 0) : p • L = -L := by
  have e := kill_of_dvd hd h
  rwa [add_smul, one_smul, add_eq_zero_iff_eq_neg] at e

/-- The f and f⁻ terms, with the scale on the second term built in. -/
def g (L R : 𝕋) (p : ℕ) (x : 𝕋) := (p:ℝ) * arc L R x + arc (-R) (-L) (p • x)

def G (L R : 𝕋) (p : ℕ) (A : Finset ℕ) (x : 𝕋) := ∑ a ∈ A, g L R p (a • x)

def jump (L R : 𝕋) (p : ℕ) (x : 𝕋) := (p:ℝ) * edge L R x + edge (-R) (-L) (p • x)

/-- The grid consists of the distinct points r/p for 0 ≤ r < p. -/
theorem reflection_sum (hp : 0 < p) (hd : D ∣ p+1) (hL : D • L = 0) (hR : D • R = 0)
    (x : 𝕋) :
    ∑ u ∈ tor p, arc L R (x + u) = -arc (-R) (-L) (p • x) := by
  rw [arc_sum hp, reflect hd hL, reflect hd hR]
  unfold arc
  ring

theorem cancellation (hp : 0 < p) (hd : D ∣ p+1) (hL : D • L = 0) (hR : D • R = 0)
    (x : 𝕋) : ∑ u ∈ tor p, g L R p (x + u) = 0 := by
  unfold g
  rw [sum_add_distrib, ← Finset.mul_sum, reflection_sum hp hd hL hR]
  have e : ∀ u ∈ tor p, p • (x + u) = p • x := by
    intro u hu
    rw [smul_add, (mem_tor hp).mp hu, add_zero]
  rw [sum_congr rfl (fun u hu => congrArg (arc (-R) (-L)) (e u hu)),
    sum_const, tor_card, nsmul_eq_mul]
  ring

lemma rep_neg (h : 0 < rep L) : rep (-L) = 1 - rep L := by
  have e : -L = ((1 - rep L : ℝ) : 𝕋) := by
    rw [AddCircle.coe_sub, rep_cast, AddCircle.coe_period, zero_sub]
  rw [e, rep_of_bounds (by linarith [(rep_mem L).2]) (by linarith)]

lemma origin (hl : 0 < rep L) (hr : rep L < rep R) (p : ℕ) :
    g L R p 0 = -((p:ℝ)+1) * (rep R - rep L) := by
  simp only [g, smul_zero, arc, zero_sub, neg_neg, rep_neg hl, rep_neg (hl.trans hr)]
  ring

/-- The value immediately to the left of -z, including the case z = 0. -/
private lemma rep_from_left (z : 𝕋) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, rep (-z - (t:𝕋)) = 1 - rep z - t := by
  have ht : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_zero] using (continuous_neg.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  filter_upwards [ht.eventually (rep_near (-z)), self_mem_nhdsWithin] with t he h
  have h' : -t < 0 := neg_neg_of_pos h
  simp only [AddCircle.coe_neg, h', true_and, neg_eq_zero] at he
  rw [sub_eq_add_neg, he]
  by_cases hz : z = 0
  · simp [hz]; ring
  have hz' : 0 < rep z := lt_of_le_of_ne (rep_mem z).1 (by
    intro e
    exact hz (by rw [← rep_cast z, ← e, AddCircle.coe_zero]))
  rw [rep_neg hz', ite_eq_right hz]
  ring

lemma reflection_limit (L R z : 𝕋) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, arc L R (-z - (t:𝕋)) = arc (-R) (-L) z := by
  filter_upwards [rep_from_left (z - -L), rep_from_left (z - -R)] with t h₁ h₂
  unfold arc
  rw [show -z - (t:𝕋) - R = -(z - -R) - (t:𝕋) by abel,
    show -z - (t:𝕋) - L = -(z - -L) - (t:𝕋) by abel, h₁, h₂]
  ring

theorem reflected_signal (hA : ∀ a ∈ A, 0 < a) (L R x : 𝕋) :
    ∃ y : 𝕋, signal L R A y = signal (-R) (-L) A x := by
  have hall : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a ∈ A,
      arc L R (a • (-x - (t:𝕋))) = arc (-R) (-L) (a • x) := by
    rw [eventually_all_finset]
    intro a ha
    have ha' : 0 < (a:ℝ) := Nat.cast_pos.mpr (hA _ ha)
    have ht : Tendsto (fun t : ℝ => (a:ℝ)*t) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa only [mul_zero] using (show Continuous (fun t : ℝ => (a:ℝ)*t) by
          fun_prop).tendsto 0 |>.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
      · filter_upwards [self_mem_nhdsWithin] with t h
        exact mul_pos ha' h
    filter_upwards [ht.eventually (reflection_limit L R (a • x))] with t he
    simpa only [smul_sub, smul_neg, ← AddCircle.coe_nsmul, nsmul_eq_mul] using he
  obtain ⟨t, ht⟩ := hall.exists
  exact ⟨-x - (t:𝕋), sum_congr rfl ht⟩

theorem upper (hA : ∀ a ∈ A, 0 < a) {T : ℝ} (hT : ∀ x, signal L R A x ≤ T)
    (p : ℕ) (x : 𝕋) : G L R p A x ≤ ((p:ℝ)+1)*T := by
  obtain ⟨y, hy⟩ := reflected_signal hA L R (p • x)
  have e : G L R p A x = (p:ℝ) * signal L R A x + signal L R A y := by
    rw [hy]
    simp only [G, g, signal, sum_add_distrib, Finset.mul_sum, smul_comm p]
  rw [e, add_mul, one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hT x) (by positivity)) (hT y)


theorem structured (hD : 0 < D) (hL : D • L = 0) (hR : D • R = 0)
    (hp : 0 < p) (hA : ∀ a ∈ A, 0 < a) :
    Steps D 1 (G L R p A) (fun x => ∑ a ∈ A, jump L R p (a • x)) := by
  refine Steps.sum A (fun a x => g L R p (a • x)) (fun a x => jump L R p (a • x)) ?_
  intro a ha
  have h₁ := Steps.sum (range p) (fun _ x => arc L R (a • x))
    (fun _ x => edge L R (a • x)) fun _ _ => steps_arc (hA _ ha) hD hL hR
  have h₂ := steps_arc (Nat.mul_pos hp (hA _ ha)) hD
    (show D • (-R) = 0 by rw [smul_neg, hR, neg_zero])
    (show D • (-L) = 0 by rw [smul_neg, hL, neg_zero])
  simpa only [g, jump, sum_const, card_range, nsmul_eq_mul, zero_sub, sub_neg_eq_add,
    mul_smul] using h₁.sub ((Steps.zero D 1).sub h₂)

private lemma rep_mul_le (p : ℕ) (L : 𝕋) : rep (p • L) ≤ (p:ℝ)*rep L := by
  have e : p • L = (((p:ℝ)*rep L : ℝ) : 𝕋) := by
    rw [← nsmul_eq_mul, AddCircle.coe_nsmul, rep_cast]
  rw [e, rep_coe, Int.fract]
  apply sub_le_self
  exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg p) (rep_mem L).1)

/-- At (1 - rep R)/(p max A) only the reflected left endpoint of max A fires.
The inequality follows from p L = -L even for the smallest admissible p. -/
theorem first_jump (hl : 0 < rep L) (hr : rep L < rep R) (hp : 0 < p)
    (he : p • L = -L) (hne : A.Nonempty) (hA : ∀ a ∈ A, 0 < a) :
    let x : 𝕋 := ((rep (-R) / ((p:ℝ) * A.max' hne) : ℝ) : 𝕋)
    ∑ a ∈ A, jump L R p (a • x) = 1 := by
  let b := A.max' hne
  have hb : b ∈ A := A.max'_mem hne
  have hb' : 0 < b := hA b hb
  have hneg : 0 < rep (-R) := by rw [rep_neg (hl.trans hr)]; linarith [(rep_mem R).2]
  have hlt : rep (-R) < rep (-L) := by rw [rep_neg (hl.trans hr), rep_neg hl]; linarith
  have hpl : rep (-R) < (p:ℝ)*rep L := hlt.trans_le (he ▸ rep_mul_le p L)
  let t := rep (-R) / ((p:ℝ)*b)
  have ht : 0 < t := by unfold t; positivity
  have htop : (p:ℝ)*(b*t) = rep (-R) := by
    unfold t
    rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)]
  have hsmall : (b:ℝ)*t < rep L :=
    lt_of_mul_lt_mul_left (htop.trans_lt hpl) (by positivity)
  have hval : ∀ a ∈ A, jump L R p (a • (t:𝕋)) = if a = b then 1 else 0 := by
    intro a ha
    have hab : (a:ℝ) ≤ b := by exact_mod_cast A.le_max' a ha
    have he₁ := (mul_le_mul_of_nonneg_right hab ht.le).trans_lt hsmall
    have he₂ : (p:ℝ)*(a*t) ≤ rep (-R) := by
      rw [← htop]; gcongr
    have hf : rep (a • (t:𝕋)) < rep L := by
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul, rep_of_bounds (by positivity)
        (he₁.trans (rep_mem L).2)]
      exact he₁
    have hg : rep (p • a • (t:𝕋)) = (p:ℝ)*(a*t) := by
      rw [← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul, nsmul_eq_mul]
      exact rep_of_bounds (by positivity) (he₂.trans_lt (rep_mem _).2)
    have h₁ : a • (t:𝕋) ≠ L := fun e => hf.ne (congrArg rep e)
    have h₂ : a • (t:𝕋) ≠ R := fun e => (hf.trans hr).ne (congrArg rep e)
    have h₃ : p • a • (t:𝕋) ≠ -L :=
      fun e => (he₂.trans_lt hlt).ne (hg.symm.trans (congrArg rep e))
    have h₄ : p • a • (t:𝕋) = -R ↔ a = b := by
      constructor
      · intro e
        have hh := (hg.symm.trans (congrArg rep e)).trans htop.symm
        exact_mod_cast mul_right_cancel₀ ht.ne' (mul_left_cancel₀
          (by positivity : (p:ℝ) ≠ 0) hh)
      · rintro rfl
        rw [← rep_cast (p • b • (t:𝕋)), hg, htop, rep_cast]
    simp only [jump, edge, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃, h₄,
      sub_zero, mul_zero, zero_add]
  change ∑ a ∈ A, jump L R p (a • (t:𝕋)) = 1
  rw [sum_congr rfl hval, sum_ite_eq' A b, ite_eq_left hb]

lemma integral_G (hp : 0 < p) (hA : ∀ a ∈ A, 0 < a) (L R : 𝕋) :
    Integrable (G L R p A) ∧ (∫ x, G L R p A x) = 0 := by
  have h (a) (ha : a ∈ A) : Integrable (fun x : 𝕋 => g L R p (a • x)) ∧
      (∫ x : 𝕋, g L R p (a • x)) = 0 := by
    obtain ⟨hi, ei⟩ := rep_affine (hA a ha) R
    obtain ⟨hj, ej⟩ := rep_affine (hA a ha) L
    obtain ⟨hu, eu⟩ := rep_affine (Nat.mul_pos hp (hA a ha)) (-L)
    obtain ⟨hv, ev⟩ := rep_affine (Nat.mul_pos hp (hA a ha)) (-R)
    simp only [g, arc, ← mul_smul]
    refine ⟨((hi.sub hj).const_mul _).add (hu.sub hv), ?_⟩
    have h₁ : Integrable (fun x : 𝕋 => (p:ℝ) * (rep (a • x - R) - rep (a • x - L))) :=
      (hi.sub hj).const_mul _
    have h₂ : Integrable (fun x : 𝕋 => rep ((p*a) • x - -L) - rep ((p*a) • x - -R)) :=
      hu.sub hv
    rw [integral_add h₁ h₂, integral_const_mul,
      integral_sub hi hj, integral_sub hu hv, ei, ej, eu, ev]
    ring
  have hi := fun a ha => (h a ha).1
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  unfold G
  rw [integral_finsetSum _ hi]
  exact sum_eq_zero fun a ha => (h a ha).2

end KLS.Reflection
