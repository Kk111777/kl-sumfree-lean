import SumFree.Reflection
import SumFree.Energy

/-!
# One prime and the truncated quadratic potential

The debt at level j retains precisely the elements with valuation ≥ j.
There are no contributions from earlier levels. Write U = (p+1) T.
-/
noncomputable section
open Finset MeasureTheory
namespace KLS.Reflection

variable {L R : 𝕋} {p D : ℕ} {A : Finset ℕ} {U K ρ : ℝ}

def block (A : Finset ℕ) (p j : ℕ) := A.filter fun a => vp p a = j
def tailSet (A : Finset ℕ) (p j : ℕ) := A.filter fun a => j ≤ vp p a
def M (L R : 𝕋) (p : ℕ) (A : Finset ℕ) (U : ℝ) (j : ℕ) (x : 𝕋) :=
  U - G L R p (tailSet A p j) x

lemma M_zero (L R : 𝕋) (p : ℕ) (A : Finset ℕ) (U : ℝ) (x : 𝕋) :
    M L R p A U 0 x = U - G L R p A x := by simp [M, tailSet]

lemma increment (L R : 𝕋) (p : ℕ) (A : Finset ℕ) (U : ℝ) (j : ℕ) (x : 𝕋) :
    M L R p A U (j+1) x - M L R p A U j x = G L R p (block A p j) x := by
  have e : tailSet A p j = tailSet A p (j+1) ∪ block A p j := by
    ext a; simp only [tailSet, block, mem_union, mem_filter]; grind
  have h : Disjoint (tailSet A p (j+1)) (block A p j) := by
    apply disjoint_left.mpr
    simp only [tailSet, block, mem_filter]
    omega
  unfold M G
  rw [e, sum_union h]
  ring

/-- Translation average along the next base-p digit. -/
theorem recursion (hp : p.Prime) (hA : ∀ a ∈ A, 0 < a)
    (hz : ∀ x, ∑ u ∈ tor p, g L R p (x+u) = 0) (U : ℝ) (j : ℕ) (x : 𝕋) :
    ∑ u ∈ tor p, M L R p A U j (x+liftN (p^j) u) = (p:ℝ) * M L R p A U (j+1) x := by
  have hp0 := hp.pos
  have e : tailSet A p (j+1) = (tailSet A p j).filter (fun a => j < vp p a) := by
    ext a; simp only [tailSet, mem_filter]; grind
  unfold M G
  rw [sum_sub_distrib, sum_const, tor_card, nsmul_eq_mul, mul_sub, Finset.sum_comm,
    e, sum_filter, Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro a ha
  obtain ⟨ha, hj⟩ := mem_filter.mp ha
  split
  next h =>
    have eq : ∀ u ∈ tor p, a • (x+liftN (p^j) u) = a • x := by
      intro u hu
      have hu' : p^(j+1) • liftN (p^j) u = 0 := by
        rw [pow_succ', mul_smul, liftN_mul (pow_pos hp0 _), (mem_tor hp0).mp hu]
      rw [smul_add, vp_high h hu', add_zero]
    rw [sum_congr rfl (fun u hu => congrArg (g L R p) (eq u hu)),
      sum_const, tor_card, nsmul_eq_mul]
  next h =>
    have hv : vp p a = j := by omega
    have eq (u : 𝕋) : a • (x+liftN (p^j) u) = a • x + (unitPart p a • u + 0) := by
      have ee := vp_mul p a
      rw [hv, Nat.mul_comm] at ee
      rw [smul_add, add_zero]
      congr 1
      conv_lhs => lhs; rw [← ee]
      rw [mul_smul, liftN_mul (pow_pos hp0 _)]
    simp only [eq, mul_zero]
    exact (tor_perm hp0 (vp_cop hp (hA a ha)) (smul_zero p)
      (fun u => g L R p (a • x + u))).trans (hz _)

/-- The properties needed from a sequence of nonnegative debts on the circle. -/
structure Process (p : ℕ) (U : ℝ) (F : ℕ → 𝕋 → ℝ) : Prop where
  pos : 0 < p
  avg : ∀ j x, ∑ u ∈ tor p, F j (x+liftN (p^j) u) = (p:ℝ)*F (j+1) x
  nn : ∀ j x, 0 ≤ F j x
  meas : ∀ j, Measurable (F j)
  mean : ∀ j, Integrable (F j) ∧ (∫ x, F j x) = U

lemma process (hD : 0 < D) (hp : p.Prime) (hd : D ∣ p+1) (hL : D • L = 0)
    (hR : D • R = 0) (hA : ∀ a ∈ A, 0 < a) (hu : ∀ x, G L R p A x ≤ U) :
    Process p U (M L R p A U) := by
  have ha (j) : ∀ a ∈ tailSet A p j, 0 < a := fun a h => hA a (mem_filter.mp h).1
  have he := recursion hp hA (cancellation hp.pos hd hL hR) U
  refine ⟨hp.pos, he, ?_, ?_, ?_⟩
  · intro j x
    induction j generalizing x with
    | zero => rw [M_zero]; exact sub_nonneg.mpr (hu x)
    | succ j ih =>
      apply nonneg_of_mul_nonneg_right _ (Nat.cast_pos.mpr hp.pos : (0:ℝ) < p)
      rw [← he]
      exact sum_nonneg fun _ _ => ih _
  · intro j
    exact measurable_const.sub (structured hD hL hR hp.pos (ha j)).meas
  · intro j
    obtain ⟨hi, hi'⟩ := integral_G hp.pos (ha j) L R
    have hc : Integrable (fun _ : 𝕋 => U) := integrable_const _
    refine ⟨hc.sub hi, ?_⟩
    unfold M
    rw [integral_sub hc hi, hi', sub_zero, const_circ]

variable {F : ℕ → 𝕋 → ℝ}

lemma Process.dom (h : Process p U F) (j : ℕ) (x : 𝕋) : F j x ≤ (p:ℝ)*F (j+1) x := by
  rw [← h.avg]
  have H := single_le_sum (s:=tor p) (f:=fun u => F j (x+liftN (p^j) u))
    (fun _ _ => h.nn j _) ((mem_tor h.pos).mpr (smul_zero p))
  simpa [liftN] using H

/-- Iterate only across occupied levels, even if the exponents are far apart. -/
theorem origin_bound (h : Process p U (M L R p A U)) :
    M L R p A U 0 0 ≤ (p:ℝ)^(A.image (vp p)).card * U := by
  let s := A.image (vp p)
  let n := s.sup id + 1
  have hn : ∀ j ∈ s, j < n := fun j hj => Nat.lt_succ_of_le (le_sup (f:=id) hj)
  have hend : tailSet A p n = ∅ := by
    apply eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨ha, hv⟩ := mem_filter.mp ha
    exact (hn _ (mem_image_of_mem (vp p) ha)).not_ge hv
  have step (j : ℕ) : M L R p A U 0 0 ≤
      (p:ℝ)^(s.filter (· < j)).card * M L R p A U j 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      by_cases hj : j ∈ s
      · have e : s.filter (· < j+1) = insert j (s.filter (· < j)) := by
          ext i; simp only [mem_insert, mem_filter]; grind
        rw [e, card_insert_of_notMem (by simp), pow_succ, mul_assoc]
        exact ih.trans (mul_le_mul_of_nonneg_left (h.dom j 0) (by positivity))
      · have e : s.filter (· < j+1) = s.filter (· < j) := by
          ext i; simp only [mem_filter]; grind
        have he : block A p j = ∅ := by
          apply eq_empty_of_forall_notMem
          intro a ha
          exact hj (mem_image.mpr ⟨a,mem_filter.mp ha |>.1,mem_filter.mp ha |>.2⟩)
        have ht := increment L R p A U j 0
        rw [he, G, sum_empty, sub_eq_zero] at ht
        rwa [e, ht]
  have H := step n
  rw [filter_true_of_mem hn, M, M, hend, G, G, sum_empty, sub_zero] at H
  exact H


namespace Process

def potential (F : ℕ → 𝕋 → ℝ) (K : ℝ) (j : ℕ) :=
  ∫ x, phi K (F j x)

def gain (F : ℕ → 𝕋 → ℝ) (p : ℕ) (K : ℝ) (j : ℕ) (x : 𝕋) :=
  (∑ u ∈ tor p, phi K (F j (x+liftN (p^j) u))) - (p:ℝ)*phi K (F (j+1) x)

lemma gain_nn (h : Process p U F) (K : ℝ) (j : ℕ) (x : 𝕋) :
    0 ≤ gain F p K j x := by
  apply finite_gain (tor p) (fun u => F j (x+liftN (p^j) u)) (F (j+1) x) K
    (by rw [tor_card, h.avg]) |>.trans
  simp only [tor_card, gain, le_refl]

/-- When p times the mean fits below K, the full gain is the sum of squares. -/
lemma quadratic (h : Process p U F) (j : ℕ) (x : 𝕋) (hc : (p:ℝ)*F (j+1) x ≤ K) :
    gain F p K j x = ∑ u ∈ tor p, (F j (x+liftN (p^j) u) - F (j+1) x)^2 := by
  let y := F (j+1) x
  let f := fun u => F j (x+liftN (p^j) u)
  have he : ∑ u ∈ tor p, f u = (p:ℝ)*y := h.avg j x
  have hy : y ≤ K := (le_mul_of_one_le_left (h.nn _ _)
    (show (1:ℝ) ≤ p by exact_mod_cast h.pos)).trans hc
  have eq : ∀ u ∈ tor p, phi K (f u) =
      (f u - y)^2 + phi K y - 2*(K-y)*(f u-y) := by
    intro u hu
    have hb : f u ≤ K := (single_le_sum (f:=f) (fun _ _ => h.nn j _) hu).trans
      (he.le.trans hc)
    unfold phi
    rw [max_eq_left (sub_nonneg.mpr hb), max_eq_left (sub_nonneg.mpr hy)]
    ring
  change (∑ u ∈ tor p, phi K (f u)) - (p:ℝ)*phi K y = ∑ u ∈ tor p, (f u-y)^2
  rw [sum_congr rfl eq, sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum,
    sum_sub_distrib, he, sum_const, sum_const, tor_card, nsmul_eq_mul, nsmul_eq_mul]
  ring

lemma phi_integrable (h : Process p U F) (hK : 0 < K) (j : ℕ) :
    Integrable (fun x => phi K (F j x)) := by
  refine Integrable.of_bound ?_ (K^2) ?_
  · exact (((measurable_const.sub (h.meas j)).max measurable_const).pow_const
      (2:ℕ)).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact phi_cap hK.le (h.nn j x)

lemma gain_integral (h : Process p U F) (hK : 0 < K) (j : ℕ) :
    Integrable (gain F p K j) ∧
      (∫ x, gain F p K j x) = (p:ℝ)*(potential F K j - potential F K (j+1)) := by
  let f := fun i x => phi K (F i x)
  have hi (i) : Integrable (f i) := h.phi_integrable hK i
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


/-- Markov's inequality removes at most half of the large-increment set. -/
lemma good_mass (h : Process p U F) (hu : 0 < U) (hr : 0 < ρ) (j : ℕ)
    (ho : ρ ≤ volume.real {x | 1/2 ≤ |F (j+1) x - F j x|}) :
    ρ/2 ≤ volume.real {x | 1/2 ≤ |F (j+1) x - F j x| ∧ F (j+1) x ≤ 2*U/ρ} := by
  let S := {x | 1/2 ≤ |F (j+1) x - F j x| ∧ F (j+1) x ≤ 2*U/ρ}
  let B := {x | 2*U/ρ ≤ F (j+1) x}
  obtain ⟨hi, he⟩ := h.mean (j+1)
  have hmark : (2*U/ρ) * volume.real B ≤ U :=
    (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall (h.nn (j+1)))
      hi (2*U/ρ)).trans_eq he
  have hb : volume.real B ≤ ρ/2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*U/ρ by positivity)
    exact hmark.trans_eq (by field_simp)
  have hs : ρ ≤ volume.real S + volume.real B := by
    refine ho.trans ((measureReal_mono ?_).trans (measureReal_union_le S B))
    intro x hx
    exact (le_total (F (j+1) x) (2*U/ρ)).imp (fun he => ⟨hx,he⟩) id
  change ρ/2 ≤ volume.real S
  linarith

/-- This is p times the drop in the integrated potential. -/
lemma gain_lower (h : Process p U F) (hu : 0 < U) (hr : 0 < ρ) (j : ℕ)
    (ho : ρ ≤ volume.real {x | 1/2 ≤ |F (j+1) x - F j x|}) :
    ρ/8 ≤ ∫ x, gain F p (2*p*U/ρ) j x := by
  let S := {x | 1/2 ≤ |F (j+1) x - F j x| ∧ F (j+1) x ≤ 2*U/ρ}
  have hs : MeasurableSet S :=
    (measurableSet_le measurable_const ((h.meas (j+1)).sub (h.meas j)).abs).inter
      (measurableSet_le (h.meas (j+1)) measurable_const)
  have hp := h.pos
  let K := 2*(p:ℝ)*U/ρ
  have hk : 0 < K := by unfold K; positivity
  have hm : ρ/2 ≤ volume.real S := h.good_mass hu hr j ho
  calc
    ρ/8 ≤ volume.real S * (1/4) := by linarith
    _ = ∫ x, S.indicator (fun _ => (1/4:ℝ)) x := by
      rw [integral_indicator_const _ hs, smul_eq_mul]
    _ ≤ ∫ x, gain F p K j x := by
      apply integral_mono ((integrable_const _).indicator hs) (h.gain_integral hk j).1
      intro x
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx]
        obtain ⟨hx,hy⟩ := hx
        have hcap : (p:ℝ)*F (j+1) x ≤ K :=
          (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg p)).trans_eq (by unfold K; ring)
        rw [h.quadratic j x hcap]
        refine le_trans ?_ (single_le_sum (f:=fun u =>
          (F j (x+liftN (p^j) u) - F (j+1) x)^2) (fun _ _ => sq_nonneg _)
          ((mem_tor hp).mpr (smul_zero p)))
        have hq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hx 2
        rw [sq_abs] at hq
        simp only [liftN, rep_zero, zero_div, AddCircle.coe_zero, add_zero]
        nlinarith
      · rw [Set.indicator_of_notMem hx]
        exact h.gain_nn K j x

theorem count (h : Process p U F) (hu : 0 < U) (hr : 0 < ρ) (s : Finset ℕ)
    (ho : ∀ j ∈ s, ρ ≤ volume.real {x | 1/2 ≤ |F (j+1) x - F j x|}) :
    (s.card:ℝ) ≤ 32*(p:ℝ)^3/ρ^3 * U^2 := by
  have hp := h.pos
  let K := 2*(p:ℝ)*U/ρ
  have hk : 0 < K := by unfold K; positivity
  let n := s.sup id + 1
  have hs : s ⊆ range n := fun j hj => mem_range.mpr (Nat.lt_succ_of_le
    (show j ≤ s.sup id from le_sup (f:=id) hj))
  have h0 : potential F K 0 ≤ K^2 :=
    (integral_mono (h.phi_integrable hk 0) (integrable_const _) fun x =>
      phi_cap hk.le (h.nn 0 x)).trans_eq (const_circ _)
  have hn : 0 ≤ potential F K n := integral_nonneg fun _ => sq_nonneg _
  apply le_of_mul_le_mul_right _ (show 0 < ρ/8 by positivity)
  calc
    _ = ∑ _ ∈ s, ρ/8 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ s, (∫ x, gain F p K j x) := sum_le_sum fun j hj => h.gain_lower hu hr j (ho j hj)
    _ ≤ ∑ j ∈ range n, (∫ x, gain F p K j x) :=
      sum_le_sum_of_subset_of_nonneg hs fun j _ _ => integral_nonneg (h.gain_nn K j)
    _ = (p:ℝ)*(potential F K 0 - potential F K n) := by
      simp_rw [fun j => (h.gain_integral hk j).2]
      rw [← Finset.mul_sum, sum_range_sub']
    _ ≤ (p:ℝ)*K^2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by unfold K; field_simp; ring

end Process
end KLS.Reflection
