import SumFree.Orbits

/-! From sparse close pairs to a uniform lower bound for the size of a level set.
A jump which is isolated among its possible denominators contributes a whole
half-interval. The support may include zero (denominator one). -/
noncomputable section
open Finset MeasureTheory Filter
open scoped Classical Topology
namespace KLS

variable {D H : ℕ} {f J : 𝕋 → ℝ}

private lemma dist_offset (x : 𝕋) {t : ℝ} (ht : |t| ≤ 1/2) :
    dist (x+(t:𝕋)) x = |t| := by
  rw [dist_eq_norm, add_sub_cancel_left]
  exact (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by simpa only [abs_one] using ht)

/-- On a connected interval on which no jump is met, the lifted step function is constant. -/
private lemma equal_on_arc (hf : Steps D H f J) {x : 𝕋} {s : Set ℝ}
    (hs : IsPreconnected s) (hz : ∀ t ∈ s, J (x+(t:𝕋)) = 0)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    f (x+(a:𝕋)) = f (x+(b:𝕋)) := by
  let g : s → ℝ := fun y => f (x+((y:ℝ):𝕋))
  have hg : IsLocallyConstant g := by
    refine (IsLocallyConstant.iff_eventually_eq g).mpr ?_
    intro y
    have hm : Tendsto (fun u : s => (u:ℝ)-(y:ℝ)) (𝓝 y) (𝓝 0) := by
      have hc : Continuous (fun u : s => (u:ℝ)-(y:ℝ)) := by fun_prop
      simpa only [sub_self] using hc.tendsto y
    filter_upwards [hm.eventually (hf.local_eq (x+((y:ℝ):𝕋)))] with u hu
    have he : x+((y:ℝ):𝕋)+(((u:ℝ)-(y:ℝ):ℝ):𝕋) = x+((u:ℝ):𝕋) := by
      rw [AddCircle.coe_sub]
      abel
    simp only [he, hz _ y.property, ite_self, sub_zero] at hu
    exact hu
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  exact hg.apply_eq_of_preconnectedSpace ⟨a,ha⟩ ⟨b,hb⟩

/-- The left and right values persist throughout a jump-free punctured neighborhood. -/
private lemma persist (hf : Steps D H f J) {x : 𝕋} {R : ℝ}
    (hR : 0 < R) (hR' : R ≤ 1)
    (hiso : ∀ y : 𝕋, 0 < dist y x → dist y x < R → J y = 0)
    {t : ℝ} (ht : 0 < |t|) (ht' : |t| < R/2) :
    f (x+(t:𝕋)) = f x - (if t < 0 then J x else 0) := by
  obtain ⟨d, hd, he⟩ := Metric.eventually_nhds_iff.mp (hf.local_eq x)
  obtain ⟨u, hu, hu'⟩ := exists_between (show 0 < min d (R/2) by positivity)
  obtain ⟨hud, huR⟩ := lt_min_iff.mp hu'
  have hz : ∀ v : ℝ, 0 < |v| → |v| < R/2 → J (x+(v:𝕋)) = 0 := by
    intro v hv hv'
    have hvd := dist_offset x (show |v| ≤ 1/2 by linarith)
    exact hiso _ (by rwa [hvd]) (by rw [hvd]; linarith)
  rcases (abs_pos.mp ht).lt_or_gt with h|h
  · have htz : ∀ v ∈ Set.Ioo (-(R/2)) (0:ℝ), J (x+(v:𝕋)) = 0 := by
      rintro v ⟨hv,hv'⟩
      exact hz v (abs_pos.mpr hv'.ne) (by rw [abs_of_neg hv']; linarith)
    rw [equal_on_arc hf isPreconnected_Ioo htz (a:=t) (b:=-u)
      ⟨(abs_lt.mp ht').1,h⟩ ⟨neg_lt_neg huR,neg_lt_zero.mpr hu⟩]
    rw [he (show dist (-u) 0 < d by simpa [Real.dist_eq,abs_of_pos hu] using hud),
      ite_eq_left h, ite_eq_left (neg_lt_zero.mpr hu)]
  · have htz : ∀ v ∈ Set.Ioo (0:ℝ) (R/2), J (x+(v:𝕋)) = 0 := by
      rintro v ⟨hv,hv'⟩
      exact hz v (abs_pos.mpr hv.ne') (by rwa [abs_of_pos hv])
    rw [equal_on_arc hf isPreconnected_Ioo htz (a:=t) (b:=u)
      ⟨h,(abs_lt.mp ht').2⟩ ⟨hu,huR⟩]
    rw [he (show dist u 0 < d by simpa [Real.dist_eq,abs_of_pos hu] using hud),
      ite_eq_right (not_lt.mpr h.le), ite_eq_right (not_lt.mpr hu.le)]

/-- Translate and project a real interval of length at most one period. -/
private lemma volume_arc_le (x : 𝕋) {U : Set 𝕋} (hU : MeasurableSet U)
    {a b : ℝ} (ha : -1/2 ≤ a) (hb : b ≤ 1/2) (hab : a ≤ b)
    (hin : ∀ t ∈ Set.Ioo a b, x+(t:𝕋) ∈ U) : b-a ≤ volume.real U := by
  have hm := (measurePreserving_add_left (volume : Measure 𝕋) x).comp
    (AddCircle.measurePreserving_mk 1 (-1/2))
  rw [← hm.measureReal_preimage hU.nullMeasurableSet,
    measureReal_restrict_apply (hU.preimage hm.measurable), ← Real.volume_real_Ioo_of_le hab]
  refine measureReal_mono ?_ (measure_ne_top_of_subset Set.inter_subset_right
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  rintro t ⟨ht,ht'⟩
  exact ⟨hin _ ⟨ht,ht'⟩,ha.trans_lt ht,by linarith⟩

/-- At an isolated jump, at least one whole side has size bounded away from zero. -/
private lemma jump_volume (hf : Steps D H f J) (hH : 0 < H) {x : 𝕋} (hx : J x ≠ 0)
    {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1)
    (hiso : ∀ y : 𝕋, 0 < dist y x → dist y x < R → J y = 0) :
    R/2 ≤ volume.real (Metric.ball x (R/2) ∩ {y : 𝕋 | 1/(2*(H:ℝ)) ≤ |f y|}) := by
  let η := 1 / (2*(H:ℝ))
  let U := Metric.ball x (R/2) ∩ {y : 𝕋 | η ≤ |f y|}
  have hU : MeasurableSet U :=
    measurableSet_ball.inter (measurableSet_le measurable_const hf.meas.abs)
  have hlarge : η ≤ |f x| ∨ η ≤ |f x - J x| := by
    have hh : 1 / (H:ℝ) ≤ |J x| := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hH), mul_comm]
      exact hf.jump_size hx hH
    have htriangle := abs_sub (f x) (f x-J x)
    rw [sub_sub_cancel] at htriangle
    have he : 1 / (H:ℝ) = 2 * η := by unfold η; ring
    by_contra! h
    linarith [h.1,h.2]
  have hhit : ∀ t : ℝ, 0 < |t| → |t| < R/2 →
      η ≤ |f x - (if t < 0 then J x else 0)| → x+(t:𝕋) ∈ U := by
    intro t ht ht' hf'
    refine ⟨Metric.mem_ball.mpr ?_, ?_⟩
    · rwa [dist_offset x (by linarith : |t| ≤ 1/2)]
    · change η ≤ |f (x+(t:𝕋))|
      rwa [persist hf hR hR' hiso ht ht']
  rcases hlarge with h|h
  · conv_lhs => rw [← sub_zero (R/2)]
    refine volume_arc_le x hU (a:=0) (b:=R/2) (by linarith) (by linarith) (by linarith) ?_
    rintro t ⟨ht,ht'⟩
    apply hhit t (abs_pos.mpr ht.ne') (by rwa [abs_of_pos ht])
    simpa only [ite_eq_right (not_lt.mpr ht.le), sub_zero] using h
  · conv_lhs => rw [show R/2 = (0:ℝ) - (-(R/2)) by ring]
    refine volume_arc_le x hU (a:=-(R/2)) (b:=0) (by linarith) (by linarith) (by linarith) ?_
    rintro t ⟨ht,ht'⟩
    apply hhit t (abs_pos.mpr ht'.ne) (by rw [abs_of_neg ht']; linarith)
    simpa only [ite_eq_left ht'] using h

/-- Disjoint balls about the separated jumps accumulate their lower bounds. -/
private lemma sum_jump_volume (hf : Steps D H f J) (hH : 0 < H)
    {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1)
    (G : Finset 𝕋) (hG : ∀ x ∈ G, J x ≠ 0)
    (hiso : ∀ x ∈ G, ∀ y : 𝕋, 0 < dist y x → dist y x < R → J y = 0) :
    (G.card : ℝ) * (R/2) ≤ volume.real {y : 𝕋 | 1/(2*(H:ℝ)) ≤ |f y|} := by
  let U := {y : 𝕋 | 1/(2*(H:ℝ)) ≤ |f y|}
  let E := fun x : 𝕋 => Metric.ball x (R/2) ∩ U
  have hE : ∀ x ∈ G, MeasurableSet (E x) :=
    fun _ _ => measurableSet_ball.inter (measurableSet_le measurable_const hf.meas.abs)
  have hdis : Set.PairwiseDisjoint (G : Set 𝕋) E := by
    intro x hx y hy hne
    have hs : R ≤ dist x y := by
      by_contra! hc
      exact hG x hx (hiso y hy x (dist_pos.mpr hne) hc)
    exact (Metric.ball_disjoint_ball (show R/2 + R/2 ≤ dist x y by linarith)).mono
      Set.inter_subset_left Set.inter_subset_left
  calc
    _ = ∑ _ ∈ G, R/2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ G, volume.real (E x) :=
      Finset.sum_le_sum fun x hx => jump_volume hf hH (hG x hx) hR hR' (hiso x hx)
    _ = volume.real (⋃ x ∈ G, E x) := (measureReal_biUnion_finset hdis hE).symm
    _ ≤ volume.real U := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      exact Set.iUnion₂_subset fun _ _ => Set.inter_subset_right

/-- A positive fraction of the genuine jumps are separated from every other
possible jump. Each gives a disjoint interval of length δ/(2·#S). -/
theorem visible_of_sparse (hs : SparsePairs) : Visible := by
  intro D H hD hH
  have hD' : (0:ℝ) < D := Nat.cast_pos.mpr hD
  obtain ⟨δ,hδ,hδ',hpair⟩ := hs (1/(2*(D:ℝ))) (by positivity)
  refine ⟨1/(2*(H:ℝ)),δ/(4*(D:ℝ)),by positivity,by positivity,?_⟩
  intro f J hf hne
  obtain ⟨s,hpos,hn,hcover,hbound⟩ := jump_centers hD hf hne
  let S := centers s
  let R := δ / (S.card:ℝ)
  let T := S.filter fun x => J x ≠ 0
  let P := (closePairs S R).image Prod.snd
  let G := T \ P
  have hS : (1:ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr hn
  have hS' : (0:ℝ) < S.card := by linarith
  have hR : 0 < R := by unfold R; positivity
  have hR' : R ≤ 1 := (div_le_one hS').mpr (hδ'.le.trans hS)
  have hG : ∀ x ∈ G, J x ≠ 0 :=
    fun _ hx => ((mem_filter (p:=fun z => J z ≠ 0)).mp (mem_sdiff.mp hx).1).2
  have hiso : ∀ x ∈ G, ∀ y : 𝕋, 0 < dist y x → dist y x < R → J y = 0 := by
    intro x hx y hd he
    by_contra hy
    have hxs : x ∈ S := (mem_filter.mp (mem_sdiff.mp hx).1).1
    apply (mem_sdiff.mp hx).2
    refine mem_image.mpr ⟨(y,x),?_,rfl⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hcover y hy,hxs⟩,hd,he⟩
  have hcount : (S.card:ℝ)/(2*D) ≤ (G.card:ℝ) := by
    have ht : (S.card:ℝ) ≤ (D:ℝ)*T.card := by exact_mod_cast hbound
    have ht' : (S.card:ℝ)/(D:ℝ) ≤ T.card :=
      (div_le_iff₀ hD').mpr (by rwa [mul_comm])
    have hp : (P.card:ℝ) ≤ (S.card:ℝ)/(2*D) := by
      calc
        _ ≤ ((closePairs S R).card:ℝ) := by exact_mod_cast Finset.card_image_le
        _ ≤ 1/(2*(D:ℝ))*S.card := hpair s hpos hn
        _ = _ := by ring
    have he : (T.card:ℝ) ≤ (G.card:ℝ) + P.card := by
      exact_mod_cast (Finset.card_le_card_sdiff_add_card (s:=T) (t:=P))
    have hhalf : (S.card:ℝ)/D = 2 * ((S.card:ℝ)/(2*D)) := by ring
    linarith
  calc
    δ / (4*(D:ℝ)) = ((S.card:ℝ)/(2*D)) * (R/2) := by
      unfold R; field_simp; norm_num
    _ ≤ (G.card:ℝ) * (R/2) := mul_le_mul_of_nonneg_right hcount (by positivity)
    _ ≤ _ := sum_jump_volume hf hH hR hR' G hG hiso

/-- For integer jumps, a separated subset yields an explicit 1/2-level estimate. -/
theorem Steps.mass_of_isolated (hf : Steps D 1 f J) {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1)
    (G : Finset 𝕋) (hG : ∀ x ∈ G, J x ≠ 0)
    (hiso : ∀ x ∈ G, ∀ y : 𝕋, 0 < dist y x → dist y x < R → J y = 0) :
    (G.card : ℝ) * (R/2) ≤ volume.real {y : 𝕋 | 1/2 ≤ |f y|} := by
  simpa only [Nat.cast_one, mul_one] using sum_jump_volume hf one_pos hR hR' G hG hiso

end KLS
