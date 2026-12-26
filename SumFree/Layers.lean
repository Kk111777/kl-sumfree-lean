import SumFree.Basic

/-! A p-adic filtration of the sum of arcs. -/
noncomputable section
open Finset MeasureTheory MeasureTheory.Measure
namespace KLS

def vp (p a : ℕ) := a.factorization p

def unitPart (p a : ℕ) := a / p ^ vp p a

lemma vp_mul (p a : ℕ) : p ^ vp p a * unitPart p a = a :=
  Nat.ordProj_mul_ordCompl_eq_self a p

lemma vp_cop {p a : ℕ} (hp : p.Prime) (ha : 0 < a) : (unitPart p a).Coprime p :=
  (Nat.coprime_ordCompl hp ha.ne').symm

lemma unitPart_pos {a : ℕ} (p : ℕ) (ha : 0 < a) : 0 < unitPart p a := Nat.ordCompl_pos _ ha.ne'

lemma vp_high {p a j : ℕ} (hj : j < vp p a) {z : 𝕋} (hz : p^(j+1) • z = 0) :
    a • z = 0 := by
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
    ((addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz).trans
      ((Nat.pow_dvd_pow p hj).trans (Nat.ordProj_dvd a p)))

lemma vp_low {p a j : ℕ} (hj : vp p a ≤ j) :
    p ^ (j-vp p a) * a = p ^ j * unitPart p a := by
  calc
    _ = p ^ (j-vp p a) * (p ^ vp p a * unitPart p a) := by rw [vp_mul]
    _ = _ := by rw [← Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hj]

def rowAvg (l r : 𝕋) (p j a : ℕ) (x : 𝕋) : ℝ :=
  let t := j - vp p a
  arc (p^t • l) (p^t • r) ((p^t * a) • x) / (p:ℝ)^t

def layer (l r : 𝕋) (A : Finset ℕ) (p j : ℕ) (x : 𝕋) : ℝ :=
  ∑ a ∈ A, rowAvg l r p j a x

def signal (l r : 𝕋) (A : Finset ℕ) (x : 𝕋) : ℝ :=
  ∑ a ∈ A, arc l r (a • x)

lemma row_high {p j a : ℕ} (h : j ≤ vp p a) (l r x : 𝕋) :
    rowAvg l r p j a x = arc l r (a • x) := by
  simp [rowAvg, Nat.sub_eq_zero_of_le h]

lemma row_low {p j a : ℕ} (h : vp p a ≤ j) (l r x : 𝕋) :
    rowAvg l r p j a x =
      arc (p^(j-vp p a) • l) (p^(j-vp p a) • r)
        ((p^j * unitPart p a) • x) / (p:ℝ)^(j-vp p a) := by
  simp only [rowAvg, vp_low h]

lemma layer_zero (l r : 𝕋) (A : Finset ℕ) (p : ℕ) :
    layer l r A p 0 = signal l r A := by
  funext x
  exact sum_congr rfl (fun _ _ => row_high (Nat.zero_le _) _ _ _)

lemma row_shift {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (l r : 𝕋) (j : ℕ) (x : 𝕋) :
    ∑ u ∈ tor p, rowAvg l r p j a (x+liftN (p^j) u) =
      (p:ℝ) * rowAvg l r p (j+1) a x := by
  have hp0 := hp.pos
  have hp' : (p:ℝ) ≠ 0 := by positivity
  by_cases hj : vp p a ≤ j
  · simp only [row_low hj, row_low (Nat.le_succ_of_le hj)]
    have he : ∀ u : 𝕋, (p^j * unitPart p a) • (x + liftN (p^j) u) =
        (p^j * unitPart p a) • x + unitPart p a • u := by
      intro u
      rw [smul_add, Nat.mul_comm, mul_smul, mul_smul, liftN_mul (pow_pos hp0 _)]
    simp only [he, ← sum_div, arc_sum_coprime hp0 (vp_cop hp ha)]
    rw [show j + 1 - vp p a = j - vp p a + 1 by omega, pow_succ' p, pow_succ' p j,
      pow_succ' (p:ℝ), Nat.mul_assoc, mul_smul p, mul_smul p, mul_smul p]
    field_simp
  · push Not at hj
    have he : ∀ u ∈ tor p, rowAvg l r p j a (x+liftN (p^j) u) =
        rowAvg l r p (j+1) a x := by
      intro u hu
      have hk : p^(j+1) • liftN (p^j) u = 0 := by
        rw [pow_succ', mul_smul, liftN_mul (pow_pos hp0 _), (mem_tor hp0).mp hu]
      rw [row_high hj.le, row_high hj, smul_add, vp_high hj hk, add_zero]
    rw [sum_congr rfl he, sum_const, tor_card, nsmul_eq_mul]

lemma layer_shift {p : ℕ} (hp : p.Prime) {A : Finset ℕ} (hA : ∀ a ∈ A, 0 < a)
    (l r : 𝕋) (j : ℕ) (x : 𝕋) :
    ∑ u ∈ tor p, layer l r A p j (x+liftN (p^j) u) =
      (p:ℝ) * layer l r A p (j+1) x := by
  unfold layer
  rw [Finset.sum_comm, Finset.mul_sum]
  exact sum_congr rfl fun _ ha => row_shift hp (hA _ ha) _ _ _ _


lemma layer_fixed (A : Finset ℕ) (l r : 𝕋) (p j : ℕ) (x z : 𝕋) (hz : p^j • z = 0) :
    layer l r A p j (x+z) = layer l r A p j x := by
  apply sum_congr rfl
  intro a _
  have hd : p^j ∣ p^(j-vp p a) * a := by
    rcases le_total (vp p a) j with h|h
    · rw [vp_low h]; exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right ((Nat.pow_dvd_pow p h).trans (Nat.ordProj_dvd _ _)) _
  have h0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp
    ((addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz).trans hd)
  simp only [rowAvg, smul_add, h0, add_zero]

lemma layer_shift_repr (A : Finset ℕ) (l r : 𝕋) {p : ℕ} (hp : p.Prime)
    (j : ℕ) (x h : 𝕋) (hh : p^(j+1) • h = 0) :
    ∃ u ∈ tor p, layer l r A p j (x+liftN (p^j) u) = layer l r A p j (x+h) := by
  refine ⟨p^j • h, (mem_tor hp.pos).mpr (by rwa [← mul_smul, ← pow_succ']), ?_⟩
  let z := liftN (p^j) (p^j • h)
  have hz : p^j • (z-h) = 0 := by
    rw [smul_sub, liftN_mul (pow_pos hp.pos _), sub_self]
  have he := layer_fixed A l r p j (x+h) (z-h) hz
  rw [show x+h+(z-h) = x+z by abel] at he
  exact he

lemma layer_bound {A : Finset ℕ} (hA : ∀ a ∈ A, 0 < a) {l r : 𝕋} {p : ℕ} (hp : p.Prime)
    {T : ℝ} (hT : ∀ x, signal l r A x ≤ T) (j : ℕ) (x : 𝕋) :
    layer l r A p j x ≤ T := by
  induction j generalizing x with
  | zero => rw [layer_zero]; exact hT x
  | succ j ih =>
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hp.pos : (0:ℝ) < p)
    rw [← layer_shift hp hA]
    simpa only [sum_const, tor_card, nsmul_eq_mul] using
      (Finset.sum_le_sum (s:=tor p) fun u _ => ih (x+liftN (p^j) u))

@[fun_prop] lemma layer_meas (A : Finset ℕ) (l r : 𝕋) (p j : ℕ) :
    Measurable (layer l r A p j) := by
  unfold layer rowAvg; fun_prop

lemma rep_integrable : Integrable rep := by
  apply Integrable.of_bound rep_meas.aestronglyMeasurable 1
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (rep_mem _).1]
    exact (rep_mem _).2.le

lemma rep_affine {n : ℕ} (hn : 0 < n) (b : 𝕋) :
    Integrable (fun x : 𝕋 => rep (n • x - b)) ∧
    (∫ x : 𝕋, rep (n • x - b)) = ∫ x : 𝕋, rep x := by
  have hm := (measurePreserving_add_right volume (-b)).comp (mp_mul hn)
  simp only [sub_eq_add_neg]
  exact ⟨hm.integrable_comp_of_integrable rep_integrable, mp_int hm rep_meas⟩

lemma layer_integral {A : Finset ℕ} (hA : ∀ a ∈ A, 0 < a) (l r : 𝕋) {p : ℕ} (hp : p.Prime)
    (j : ℕ) : Integrable (layer l r A p j) ∧ (∫ x, layer l r A p j x) = 0 := by
  have ha : ∀ a ∈ A, Integrable (rowAvg l r p j a) ∧
      (∫ x, rowAvg l r p j a x) = 0 := by
    intro a h
    let t := j - vp p a
    have hk := Nat.mul_pos (pow_pos hp.pos t) (hA a h)
    obtain ⟨hi,he⟩ := rep_affine hk (p^t • r)
    obtain ⟨hi',he'⟩ := rep_affine hk (p^t • l)
    refine ⟨(hi.sub hi').div_const _, ?_⟩
    simp only [rowAvg, arc, integral_div]
    rw [integral_sub hi hi', he, he', sub_self, zero_div]
  have h := fun a h => (ha a h).1
  refine ⟨integrable_finsetSum _ h, ?_⟩
  unfold layer
  rw [integral_finsetSum _ h]
  exact sum_eq_zero fun a h => (ha a h).2

end KLS
