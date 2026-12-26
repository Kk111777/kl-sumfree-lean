import SumFree.Basic

/-! Piecewise constant functions on the circle, with arithmetically structured jumps. -/
noncomputable section
open Finset Filter MeasureTheory
open scoped Topology
namespace KLS

lemma kill_of_dvd {n m : ℕ} {x : 𝕋} (hd : n ∣ m) (h : n • x = 0) : m • x = 0 :=
  addOrderOf_dvd_iff_nsmul_eq_zero.mp ((addOrderOf_dvd_iff_nsmul_eq_zero.mpr h).trans hd)

lemma kill_coprime {x : 𝕋} {n a : ℕ} (h : n • x = 0) (hc : n.Coprime a)
    (h' : a • x = 0) : x = 0 := by
  have hd := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h')
  rw [hc.gcd_eq_one, addOrderOf_dvd_iff_nsmul_eq_zero, one_smul] at hd
  exact hd

/-- J is the value on the right minus the left limit. -/
structure Steps (D H : ℕ) (f J : 𝕋 → ℝ) : Prop where
  meas : Measurable f
  local_eq : ∀ x : 𝕋, ∀ᶠ t : ℝ in 𝓝 0,
    f (x+(t : 𝕋)) = f x - (if t < 0 then J x else 0)
  lattice : ∀ x, ∃ z : ℤ, (H : ℝ) * J x = z
  bounded : ∃ m : ℕ, 0 < m ∧ ∀ x, J x ≠ 0 → m • x = 0
  compatible : ∀ (x : 𝕋) (a b : ℕ), (addOrderOf x).Coprime a → (addOrderOf x).Coprime b →
    a ≡ b [MOD D] → J (a • x) = J (b • x)

variable {D H : ℕ} {f g J K : 𝕋 → ℝ}

theorem Steps.zero (D H : ℕ) : Steps D H (fun _ => 0) (fun _ => 0) where
  meas := measurable_const
  local_eq := by simp
  lattice := fun _ => ⟨0, by simp⟩
  bounded := ⟨1, by decide, by simp⟩
  compatible := by simp

theorem Steps.sub (hf : Steps D H f J) (hg : Steps D H g K) :
    Steps D H (fun x => f x - g x) (fun x => J x - K x) where
  meas := hf.meas.sub hg.meas
  local_eq x := by
    filter_upwards [hf.local_eq x, hg.local_eq x] with t h h'
    rw [h,h']; split <;> ring
  lattice x := by
    obtain ⟨i,hi⟩ := hf.lattice x
    obtain ⟨j,hj⟩ := hg.lattice x
    exact ⟨i-j, by rw [mul_sub, hi, hj, Int.cast_sub]⟩
  bounded := by
    obtain ⟨m,hm,h⟩ := hf.bounded
    obtain ⟨n,hn,h'⟩ := hg.bounded
    refine ⟨m*n, Nat.mul_pos hm hn, fun x he => ?_⟩
    by_cases hx : J x = 0
    · exact kill_of_dvd (dvd_mul_left _ _) (h' x (by intro h0; simp [hx,h0] at he))
    · exact kill_of_dvd (dvd_mul_right _ _) (h x hx)
  compatible x a b ha hb he := by rw [hf.compatible x a b ha hb he, hg.compatible x a b ha hb he]

theorem Steps.sum {ι : Type*} (s : Finset ι) (f J : ι → 𝕋 → ℝ) (h : ∀ i ∈ s, Steps D H (f i) (J i)) :
    Steps D H (fun x => ∑ i ∈ s, f i x) (fun x => ∑ i ∈ s, J i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Steps.zero D H
  | @insert i s hi ih =>
    have h₁ := h i (mem_insert_self _ _)
    have h₂ := ih fun j hj => h _ (mem_insert_of_mem hj)
    have h₃ := h₁.sub ((Steps.zero D H).sub h₂)
    simpa only [sum_insert hi, zero_sub, sub_neg_eq_add] using h₃

theorem Steps.div (hf : Steps D H f J) (t : ℕ) (ht : 0 < t) :
    Steps D (H*t) (fun x => f x / t) (fun x => J x / t) where
  meas := hf.meas.div_const _
  local_eq x := by
    filter_upwards [hf.local_eq x] with u h
    rw [h]; split <;> ring
  lattice x := by
    obtain ⟨i,hi⟩ := hf.lattice x
    exact ⟨i, by rw [Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ (by positivity), hi]⟩
  bounded := by
    obtain ⟨m,hm,h⟩ := hf.bounded
    exact ⟨m,hm, fun x he => h x (by intro h0; simp [h0] at he)⟩
  compatible x a b ha hb he := by rw [hf.compatible x a b ha hb he]

theorem Steps.enlarge (hf : Steps D H f J) {H' : ℕ} (hd : H ∣ H') : Steps D H' f J where
  meas := hf.meas
  local_eq := hf.local_eq
  bounded := hf.bounded
  compatible := hf.compatible
  lattice x := by
    obtain ⟨i,hi⟩ := hf.lattice x
    obtain ⟨k,rfl⟩ := hd
    exact ⟨k*i, by push_cast; rw [mul_comm (H:ℝ), mul_assoc, hi]⟩

lemma rep_near (x : 𝕋) : ∀ᶠ t : ℝ in 𝓝 0,
    rep (x+(t:𝕋)) = rep x + t + (if t < 0 ∧ x = 0 then 1 else 0) := by
  by_cases hx : x = 0
  · subst x
    filter_upwards [Ioo_mem_nhds (show (-1:ℝ) < 0 by norm_num) zero_lt_one] with t ht
    obtain ⟨ha,hb⟩ := ht
    simp only [zero_add, rep_zero, and_true]
    split
    · rw [← AddCircle.coe_add_period (1:ℝ) t]; exact rep_of_bounds (by linarith) (by linarith)
    · rw [add_zero]; exact rep_of_bounds (by linarith) hb
  have hx' : 0 < rep x := lt_of_le_of_ne (rep_mem x).1 (by
    intro h
    exact hx (by rw [← rep_cast x, ← h, AddCircle.coe_zero]))
  filter_upwards [Ioo_mem_nhds (neg_neg_of_pos hx') (sub_pos.mpr (rep_mem x).2)] with t ht
  obtain ⟨ha,hb⟩ := ht
  have he : x + (t:𝕋) = ((rep x+t : ℝ) : 𝕋) := by rw [AddCircle.coe_add,rep_cast]
  rw [he, rep_of_bounds (by linarith) (by linarith)]
  simp [hx]


open scoped Classical in
def edge (l r x : 𝕋) : ℝ := (if x = l then 1 else 0) - (if x = r then 1 else 0)

lemma arc_near (l r x : 𝕋) : ∀ᶠ t : ℝ in 𝓝 0,
    arc l r (x+(t:𝕋)) = arc l r x - (if t < 0 then edge l r x else 0) := by
  classical
  filter_upwards [rep_near (x-l), rep_near (x-r)] with t hl hr
  simp only [arc, add_sub_right_comm x _ r, add_sub_right_comm x _ l, hl, hr,
    sub_eq_zero, edge]
  by_cases ht : t < 0
  · simp only [ht, ite_true, true_and]; ring
  · simp [ht]

lemma smul_eq_same_residue {x y : 𝕋} {a b : ℕ} (n : ℕ)
    (hy : D • y = 0) (ha : (addOrderOf x).Coprime a)
    (hab : a ≡ b [MOD D]) (e : n • a • x = y) : n • b • x = y := by
  have hk : D • n • x = 0 := by
    apply kill_coprime (n:=addOrderOf x) (a:=a) _ ha
    · rw [smul_comm a D, smul_comm a n, e, hy]
    · rw [smul_comm _ D, smul_comm (addOrderOf x) n, addOrderOf_nsmul_eq_zero,
        smul_zero, smul_zero]
  have hv : a • n • x = b • n • x :=
    nsmul_eq_nsmul_iff_modEq.mpr (hab.of_dvd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hk))
  rwa [smul_comm n b, ← hv, smul_comm a n]

lemma steps_arc {l r : 𝕋} {n : ℕ} (hn : 0 < n) (hD : 0 < D)
    (hl : D • l = 0) (hr : D • r = 0) :
    Steps D 1 (fun x => arc l r (n • x)) (fun x => edge l r (n • x)) where
  meas := by fun_prop
  local_eq x := by
    have h : Tendsto (fun t : ℝ => (n:ℝ)*t) (𝓝 0) (𝓝 0) :=
      by simpa only [mul_zero] using (show Continuous (fun t : ℝ => (n:ℝ)*t) by fun_prop).tendsto 0
    filter_upwards [h.eventually (arc_near l r (n • x))] with t ht
    simp only [smul_add, ← AddCircle.coe_nsmul, nsmul_eq_mul]
    have he : (n:ℝ)*t < 0 ↔ t < 0 := by
      simpa using (mul_lt_mul_iff_right₀ (Nat.cast_pos.mpr hn : (0:ℝ)<n) (b:=t) (c:=0))
    simpa only [he] using ht
  lattice x := by
    unfold edge
    split <;> split
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  bounded := by
    refine ⟨D*n, Nat.mul_pos hD hn, fun x hx => ?_⟩
    rw [mul_smul]
    by_cases hx' : n • x = l
    · rwa [hx']
    by_cases hx'' : n • x = r
    · rwa [hx'']
    simp [edge, hx', hx''] at hx
  compatible x a b ha hb hab := by
    have he : ∀ y : 𝕋, D • y = 0 → (n • a • x = y ↔ n • b • x = y) :=
      fun _ hy => ⟨smul_eq_same_residue n hy ha hab, smul_eq_same_residue n hy hb hab.symm⟩
    simp only [edge, he l hl, he r hr]


lemma steps_arc_shift {l r : 𝕋} {n : ℕ} (hn : 0 < n) (hD : 0 < D)
    (hl : D • l = 0) (hr : D • r = 0) {h : 𝕋} (hh : D • n • h = 0) :
    Steps D 1 (fun x => arc l r (n • (x+h))) (fun x => edge l r (n • (x+h))) := by
  have h1 : D • (l - n • h) = 0 := by rw [smul_sub, hl, hh, sub_zero]
  have h2 : D • (r - n • h) = 0 := by rw [smul_sub, hr, hh, sub_zero]
  convert steps_arc hn hD h1 h2 using 1
  · funext x
    unfold arc
    rw [smul_add, show n • x + n • h - r = n • x - (r - n • h) by abel,
      show n • x + n • h - l = n • x - (l - n • h) by abel]
  · funext x
    simp only [edge, smul_add, eq_sub_iff_add_eq]

lemma Steps.jump_size (h : Steps D H f J) {x : 𝕋} (hx : J x ≠ 0) (hH : 0 < H) :
    1 ≤ (H : ℝ) * |J x| := by
  obtain ⟨z,hz⟩ := h.lattice x
  have hh : (0:ℝ) < H := by positivity
  have hne : z ≠ 0 := by
    intro e
    have := mul_ne_zero hh.ne' hx
    exact this (by rw [hz,e,Int.cast_zero])
  rw [← abs_of_pos hh, ← abs_mul, hz]
  exact_mod_cast (show (1:ℤ) ≤ |z| from Int.one_le_abs hne)

end KLS
