import SumFree.Layers

/-! A bounded convex potential pays a constant cost for each observable level. -/
noncomputable section
open Finset MeasureTheory
namespace KLS

def phi (K y : ℝ) := (max (K-y) 0)^2

lemma tangent (K y a : ℝ) :
    phi K y - 2 * max (K-y) 0 * (a-y) ≤ phi K a := by
  unfold phi
  rcases le_total y K with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    rcases le_total a K with e|e
    · rw [max_eq_left (sub_nonneg.mpr e)]; nlinarith [sq_nonneg (a-y)]
    rw [max_eq_right (sub_nonpos.mpr e)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr e)]
  rw [max_eq_right (sub_nonpos.mpr h)]; simp

lemma phi_cap {K y : ℝ} (hK : 0 ≤ K) (hy : 0 ≤ y) : phi K y ≤ K^2 := by
  unfold phi
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self K hy) hK) _

lemma finite_gain {ι : Type*} (s : Finset ι) (a : ι → ℝ) (y K : ℝ)
    (hm : ∑ i ∈ s, a i = (s.card:ℝ) * y) :
    0 ≤ ∑ i ∈ s, phi K (a i) - (s.card:ℝ) * phi K y := by
  have h := sum_le_sum (s:=s) (fun i _ => tangent K y (a i))
  rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, hm, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at h
  linarith

lemma finite_jump {ι : Type*} (s : Finset ι) (a : ι → ℝ) (y K : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hm : ∑ i ∈ s, a i = (s.card:ℝ) * y)
    (hy : 0 ≤ y) (hK : (s.card:ℝ)*y ≤ K) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) :
    (a i - a j)^2 ≤ 4 * (∑ i ∈ s, phi K (a i) - (s.card:ℝ) * phi K y) := by
  have hu : y ≤ K := by
    have h : (1:ℝ) ≤ s.card := by exact_mod_cast card_pos.mpr ⟨i,hi⟩
    exact (le_mul_of_one_le_left hy h).trans hK
  have he : ∀ k ∈ s, phi K (a k) =
      (a k - y)^2 + phi K y - 2 * max (K-y) 0 * (a k-y) := by
    intro k hk
    have hb : a k ≤ K := (single_le_sum ha hk).trans (hm.le.trans hK)
    unfold phi
    rw [max_eq_left (sub_nonneg.mpr hu),max_eq_left (sub_nonneg.mpr hb)]
    ring
  have hh := sum_congr rfl he
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_sub_distrib, hm, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at hh
  have hi' := single_le_sum (f:=fun k => (a k - y)^2) (fun _ _ => sq_nonneg _) hi
  have hj' := single_le_sum (f:=fun k => (a k - y)^2) (fun _ _ => sq_nonneg _) hj
  linarith [sq_nonneg (a i + a j - 2*y)]

variable {A : Finset ℕ} {l r : 𝕋} {p : ℕ} {T K ε : ℝ}

def debt (l r : 𝕋) (A : Finset ℕ) (p : ℕ) (T : ℝ) (j : ℕ) (x : 𝕋) :=
  T - layer l r A p j x

def energy (l r : 𝕋) (A : Finset ℕ) (p : ℕ) (T K : ℝ) (j : ℕ) :=
  ∫ x, phi K (debt l r A p T j x)

def gap (l r : 𝕋) (A : Finset ℕ) (p : ℕ) (T K : ℝ) (j : ℕ) (x : 𝕋) :=
  (∑ u ∈ tor p, phi K (debt l r A p T j (x+liftN (p^j) u))) -
    (p:ℝ) * phi K (debt l r A p T (j+1) x)

def cost (l r : 𝕋) (A : Finset ℕ) (p : ℕ) (T K ε : ℝ) (j : ℕ) (x : 𝕋) :=
  gap l r A p T K j x + (ε^2 * p / K) * debt l r A p T (j+1) x

lemma debt_sum (hp : p.Prime) (hA : ∀ a ∈ A, 0 < a) (l r : 𝕋) (T : ℝ)
    (j : ℕ) (x : 𝕋) :
    ∑ u ∈ tor p, debt l r A p T j (x+liftN (p^j) u) =
      ((tor p).card:ℝ) * debt l r A p T (j+1) x := by
  unfold debt
  rw [sum_sub_distrib, layer_shift hp hA, sum_const, tor_card, nsmul_eq_mul, mul_sub]

lemma gap_nn (hp : p.Prime) (hA : ∀ a ∈ A, 0 < a) (l r : 𝕋) (T K : ℝ)
    (j : ℕ) (x : 𝕋) : 0 ≤ gap l r A p T K j x := by
  simpa only [gap, tor_card] using finite_gain _ _ _ K (debt_sum hp hA l r T j x)

lemma debt_nn (hp : p.Prime) (hA : ∀ a ∈ A, 0 < a)
    (hT : ∀ x, signal l r A x ≤ T) (j : ℕ) (x : 𝕋) :
    0 ≤ debt l r A p T j x := sub_nonneg.mpr (layer_bound hA hp hT j x)

lemma cost_nn (hp : p.Prime) (hA : ∀ a ∈ A, 0 < a)
    (hT : ∀ x, signal l r A x ≤ T) (hK : 0 < K) (ε : ℝ) (j : ℕ) (x : 𝕋) :
    0 ≤ cost l r A p T K ε j x :=
  add_nonneg (gap_nn hp hA _ _ _ _ _ _) (mul_nonneg (by positivity) (debt_nn hp hA hT _ _))


lemma cost_jump (hp : p.Prime) (hA : ∀ a ∈ A, 0 < a) (hT : ∀ x, signal l r A x ≤ T)
    (hK : 0 < K) (ε : ℝ) (j : ℕ) (x h : 𝕋) (hh : p^(j+1) • h = 0)
    (he : ε ≤ |layer l r A p j x - layer l r A p j (x+h)|) (hε : 0 ≤ ε) :
    ε^2 ≤ 4 * cost l r A p T K ε j x := by
  have hy := debt_nn hp hA hT (j+1) x
  unfold cost
  by_cases hd : (p:ℝ) * debt l r A p T (j+1) x ≤ K
  · obtain ⟨u,hu,eu⟩ := layer_shift_repr A l r hp j x 0 (by simp)
    obtain ⟨v,hv,ev⟩ := layer_shift_repr A l r hp j x h hh
    rw [add_zero] at eu
    have he' := finite_jump (tor p) (fun i => debt l r A p T j (x+liftN (p^j) i)) _ K
      (fun _ _ => debt_nn hp hA hT j _) (debt_sum hp hA l r T j x)
      hy (by rwa [tor_card]) hu hv
    rw [tor_card] at he'
    rw [show debt l r A p T j (x+liftN (p^j) u) - debt l r A p T j (x+liftN (p^j) v) =
        -(layer l r A p j x - layer l r A p j (x+h)) by
        unfold debt; rw [eu,ev]; ring, neg_sq] at he'
    refine (pow_le_pow_left₀ hε he 2).trans ?_
    rw [sq_abs]
    refine he'.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 4))
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) hy)
  · have hm : ε^2 ≤ ε^2 * p / K * debt l r A p T (j+1) x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hK, mul_assoc (ε^2) (p:ℝ)]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge hd) (sq_nonneg _)
    linarith [gap_nn hp hA l r T K j x, sq_nonneg ε]

@[fun_prop] lemma debt_meas (l r : 𝕋) (A : Finset ℕ) (p j : ℕ) (T : ℝ) :
    Measurable (debt l r A p T j) := by unfold debt; fun_prop

lemma const_circ (z : ℝ) : (∫ _x : 𝕋, z) = z := by
  rw [integral_const, measureReal_def, UnitAddCircle.measure_univ, ENNReal.toReal_one, one_smul]

lemma debt_int (hp : p.Prime) (hA : ∀ a ∈ A, 0 < a) (l r : 𝕋) (T : ℝ) (j : ℕ) :
    Integrable (debt l r A p T j) ∧ (∫ x, debt l r A p T j x) = T := by
  obtain ⟨hi,he⟩ := layer_integral hA l r hp j
  have ht : Integrable (fun _ : 𝕋 => T) := integrable_const _
  exact ⟨ht.sub hi, by unfold debt; rw [integral_sub ht hi, he, sub_zero, const_circ]⟩

lemma phi_int (hp : p.Prime) (hA : ∀ a ∈ A, 0 < a)
    (hT : ∀ x, signal l r A x ≤ T) (hK : 0 < K) (j : ℕ) :
    Integrable (fun x => phi K (debt l r A p T j x)) := by
  refine Integrable.of_bound ?_ (K^2) ?_
  · apply Measurable.aestronglyMeasurable; unfold phi; fun_prop
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact phi_cap hK.le (debt_nn hp hA hT j x)

lemma translated_integrable {f : 𝕋 → ℝ} (hf : Integrable f) (y : 𝕋) :
    Integrable (fun x : 𝕋 => f (x+y)) := by
  have e := (measurePreserving_add_right (volume : Measure 𝕋) y).integrable_comp_of_integrable hf
  exact e

lemma gap_int (hp : p.Prime) (hA : ∀ a ∈ A, 0 < a)
    (hT : ∀ x, signal l r A x ≤ T) (hK : 0 < K) (j : ℕ) :
    Integrable (gap l r A p T K j) ∧
      (∫ x, gap l r A p T K j x) =
        p * (energy l r A p T K j - energy l r A p T K (j+1)) := by
  let f := fun i x => phi K (debt l r A p T i x)
  have hi (i) : Integrable (f i) := phi_int hp hA hT hK i
  have hh : ∀ u ∈ tor p, Integrable (fun x => f j (x+liftN (p^j) u)) := by
    intro u _
    exact translated_integrable (hi j) (liftN (p^j) u)
  have hs := integrable_finsetSum (tor p) hh
  have hm := (hi (j+1)).const_mul (p:ℝ)
  refine ⟨hs.sub hm, ?_⟩
  change (∫ x : 𝕋, (∑ u ∈ tor p, f j (x+liftN (p^j) u)) - (p:ℝ)*f (j+1) x) = _
  rw [integral_sub hs hm, integral_finsetSum _ hh]
  simp only [integral_add_right_eq_self, sum_const, tor_card, nsmul_eq_mul,
    integral_const_mul, mul_sub]
  rfl


lemma cost_int (hp : p.Prime) (hA : ∀ a ∈ A, 0 < a)
    (hT : ∀ x, signal l r A x ≤ T) (hK : 0 < K) (ε : ℝ) (j : ℕ) :
    Integrable (cost l r A p T K ε j) ∧
      (∫ x, cost l r A p T K ε j x) =
        p * (energy l r A p T K j - energy l r A p T K (j+1)) + (ε^2 * p / K) * T := by
  obtain ⟨hi,he⟩ := gap_int hp hA hT hK j
  obtain ⟨hdi,hde⟩ := debt_int hp hA l r T (j+1)
  have hm := hdi.const_mul (ε^2 * p / K)
  refine ⟨hi.add hm, ?_⟩
  unfold cost
  rw [integral_add hi hm, integral_const_mul, he, hde]

lemma gap_budget (hp : p.Prime) (hA : ∀ a ∈ A, 0 < a)
    (hT : ∀ x, signal l r A x ≤ T) (hK : 0 < K) (s : Finset ℕ) :
    ∑ j ∈ s, (∫ x, gap l r A p T K j x) ≤ p * K^2 := by
  let n := s.sup id + 1
  have hs : s ⊆ range n := fun j hj => mem_range.mpr (Nat.lt_succ_of_le
    (show j ≤ s.sup id from le_sup (f:=id) hj))
  have he : energy l r A p T K 0 ≤ K^2 := by
    calc
      _ ≤ ∫ _ : 𝕋, K^2 := integral_mono (phi_int hp hA hT hK 0) (integrable_const _)
            fun x => phi_cap hK.le (debt_nn hp hA hT 0 x)
      _ = _ := const_circ _
  have he' : 0 ≤ energy l r A p T K n := integral_nonneg fun _ => sq_nonneg _
  calc
    _ ≤ ∑ j ∈ range n, (∫ x, gap l r A p T K j x) :=
      sum_le_sum_of_subset_of_nonneg hs fun j _ _ => integral_nonneg (gap_nn hp hA _ _ _ _ _)
    _ = p * (energy l r A p T K 0 - energy l r A p T K n) := by
      simp_rw [fun j => (gap_int hp hA hT hK j).2]
      rw [← Finset.mul_sum, sum_range_sub']
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma cost_budget (hp : p.Prime) (hA : ∀ a ∈ A, 0 < a)
    (hT : ∀ x, signal l r A x ≤ T) (hK : 0 < K) (ε : ℝ) (s : Finset ℕ) (d : ℕ) :
    ∑ j ∈ s, (∫ x, cost l r A p T K ε (j+d) x) ≤
      p * K^2 + s.card * ((ε^2 * p / K) * T) := by
  have h1 : ∀ i, (∫ x, cost l r A p T K ε i x) =
      (∫ x, gap l r A p T K i x) + (ε^2 * p / K) * T := by
    intro i
    rw [(cost_int hp hA hT hK ε i).2, (gap_int hp hA hT hK i).2]
  simp_rw [h1]
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  refine add_le_add_left ?_ _
  have hb := gap_budget hp hA hT hK (s.image (fun j => j+d))
  rwa [sum_image (fun a _ b _ => Nat.add_right_cancel)] at hb

end KLS
