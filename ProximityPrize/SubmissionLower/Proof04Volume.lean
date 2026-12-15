import ProximityPrize.SubmissionLower.Port79_23
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
The volume in §7 for arbitrary total and index caps. Slice off one jet
at a time. Each positive part in the primitive differentiates across
its wall, including when two endpoints lie on different sides.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

namespace Koala6979.Proof04
noncomputable section
open Part23 MeasureTheory Set Filter Topology

private def region (n:ℕ) (x y:ℝ):Set (Fin n → ℝ):=
  {u | (∀ i,0 ≤ u i) ∧ ∑ i,u i ≤ x ∧ ∑ i,u i * (i.val:ℝ) ≤ y}

private def capped (n:ℕ) (x y z:ℝ):Set (Fin (n+1) → ℝ):=
  {u | u ∈ region (n+1) x y ∧ u (Fin.last n) ≤ z}

private theorem region_closed (n:ℕ) (x y:ℝ):IsClosed (region n x y):=by
  have h:IsClosed {u:Fin n → ℝ | ∀ i,0 ≤ u i}:=by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  exact h.inter ((isClosed_le (f:=fun u:Fin n → ℝ => ∑ i,u i)
    (by fun_prop) continuous_const).inter
    (isClosed_le (f:=fun u:Fin n → ℝ => ∑ i,u i * (i.val:ℝ))
      (by fun_prop) continuous_const))

private theorem fullCap (n:ℕ) (x y:ℝ):region (n+1) x y = capped n x y x:=by
  ext u
  exact ⟨fun h => ⟨h,(Finset.single_le_sum (f:=u) (fun i _ => h.1 i)
    (Finset.mem_univ (Fin.last n))).trans h.2.1⟩,fun h => h.1⟩

private theorem slice_mem {n:ℕ} (hn:0 < n) (x y z t:ℝ) (u:Fin n → ℝ) :
    Fin.snoc u t ∈ capped n x y z ↔
      t ∈ Icc 0 (min z (min x (y / n))) ∧ u ∈ region n (x - t) (y - n*t):=by
  have hc: (∀ i,0 ≤ Fin.snoc (α:=fun _ => ℝ) u t i) ↔ (∀ i,0 ≤ u i) ∧ 0 ≤ t:=by
    constructor
    · intro h
      exact ⟨fun i => by simpa only [Fin.snoc_castSucc] using h i.castSucc,
        by simpa only [Fin.snoc_last] using h (Fin.last n)⟩
    · rintro ⟨hu,ht⟩ i
      induction i using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using ht
      | cast i => simpa only [Fin.snoc_castSucc] using hu i
  have hn' :0 < (n:ℝ):=by exact_mod_cast hn
  unfold capped region
  simp only [Set.mem_setOf_eq,hc,Fin.sum_univ_castSucc (n:=n),
    Fin.snoc_castSucc,Fin.snoc_last,Fin.val_castSucc,Fin.val_last,Set.mem_Icc,
    le_min_iff,le_div_iff₀ hn',le_sub_iff_add_le,mul_comm (n:ℝ) t]
  constructor
  · rintro ⟨⟨⟨hu,ht⟩,h₁,h₂⟩,hz⟩
    have a:0 ≤ ∑ i,u i:=Finset.sum_nonneg (fun i _ => hu i)
    have b:0 ≤ ∑ i,u i * (i.val:ℝ):=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hu i) (Nat.cast_nonneg _))
    exact ⟨⟨ht,hz,by linarith,by linarith⟩,hu,h₁,h₂⟩
  · rintro ⟨⟨ht,hz,_⟩,hu,h₁,h₂⟩
    exact ⟨⟨⟨hu,ht⟩,h₁,h₂⟩,hz⟩

private def Size {n:ℕ} (S:Set (Fin n → ℝ)) (b:ℝ):Prop:=
  volume S = ENNReal.ofReal b ∧ 0 ≤ b

private theorem step {n:ℕ} (hn:0 < n) {x y z:ℝ} (hx:0 ≤ x) (hy:0 ≤ y)
    (hz:0 ≤ z) {f g:ℝ → ℝ → ℝ}
    (prev: ∀ a b,0 ≤ a → 0 ≤ b → Size (region n a b) (f a b))
    (hf:Continuous (fun t:ℝ => f (x-t) (y-n*t)))
    (hd: ∀ t:ℝ,HasDerivAt (fun r => -g (x-r) (y-n*r)) (f (x-t) (y-n*t)) t) :
    let u:=min z (min x (y / n))
    Size (capped n x y z) (g x y - g (x-u) (y-n*u)):=by
  let u:=min z (min x (y / n))
  let F:=fun t:ℝ => f (x-t) (y-n*t)
  have hu:0 ≤ u:=le_min hz (le_min hx (by positivity))
  have hp (t:ℝ) (ht:t ∈ Icc 0 u) :
      Size (region n (x-t) (y-n*t)) (F t):=by
    have hh:t ≤ min x (y / n):= (le_min_iff.mp ht.2).2
    obtain ⟨h,h'⟩:=le_min_iff.mp hh
    have h'' := (le_div_iff₀ (by positivity:0 < (n:ℝ))).mp h'
    exact prev _ _ (sub_nonneg.mpr h) (sub_nonneg.mpr (by rwa [mul_comm]))
  have hpos: ∀ t ∈ Icc 0 u,0 ≤ F t:=fun t ht => (hp t ht).2
  have hi: (∫ t in (0:ℝ)..u,F t) = g x y - g (x-u) (y-n*u):=by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hf.intervalIntegrable _ _)]
    simp only [sub_zero,mul_zero]
    ring
  change Size _ (g x y - g (x-u) (y-n*u))
  rw [← hi]
  refine ⟨?_,intervalIntegral.integral_nonneg hu hpos⟩
  have hm:MeasurableSet (capped n x y z):=
    ((region_closed _ _ _).inter
      (isClosed_le (continuous_apply (Fin.last n)) continuous_const)).measurableSet
  let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n + 1) => ℝ) (Fin.last n)
  have he:MeasurePreserving e:=
    volume_preserving_piFinSuccAbove (fun _:Fin (n + 1) => ℝ) (Fin.last n)
  have hsnoc (t:ℝ) (a:Fin n → ℝ):e.symm (t,a) = Fin.snoc a t:=by
    change Fin.insertNth (α:=fun _ => ℝ) (Fin.last n) t a = _
    exact Fin.insertNth_last' t a
  have hi' :IntegrableOn F (Icc 0 u):=hf.continuousOn.integrableOn_compact isCompact_Icc
  have hnn:0 ≤ᵐ[(volume:Measure ℝ).restrict (Icc 0 u)] F:=
    (ae_restrict_mem measurableSet_Icc).mono hpos
  rw [intervalIntegral.integral_of_le hu,← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal hi' hnn,← lintegral_indicator measurableSet_Icc]
  calc
    volume (capped n x y z) = volume (e.symm ⁻¹' capped n x y z):=by
      rw [← e.symm.map_apply,(he.symm e).map_eq]
    _ = ∫⁻ t,volume (Prod.mk t ⁻¹' (e.symm ⁻¹' capped n x y z)):=
      Measure.prod_apply (e.symm.measurable hm)
    _ = _:=by
      apply lintegral_congr
      intro t
      by_cases ht:t ∈ Icc 0 u
      · have hsec:Prod.mk t ⁻¹' (e.symm ⁻¹' capped n x y z) =
            region n (x-t) (y-n*t):=by
          ext a
          change e.symm (t,a) ∈ capped n x y z ↔ _
          rw [hsnoc,slice_mem hn,and_iff_right ht]
        rw [hsec,(hp t ht).1,indicator_of_mem ht]
      · have hsec:Prod.mk t ⁻¹' (e.symm ⁻¹' capped n x y z) = ∅ :=by
          ext a
          change e.symm (t,a) ∈ capped n x y z ↔ a ∈ (∅ :Set (Fin n → ℝ))
          rw [hsnoc,slice_mem hn,iff_false_intro ht,false_and,Set.mem_empty_iff_false]
        rw [hsec,measure_empty,indicator_of_notMem ht]

/-- A wall power has vanishing first derivative at the wall. -/
private theorem wall {f:ℝ → ℝ} {d t:ℝ} (h:HasDerivAt f d t) (m:ℕ) :
    HasDerivAt (fun r => (max (f r) 0)^(m+2))
      (((m+2:ℕ):ℝ) * max (f t) 0 ^ (m+1) * d) t:=by
  rcases lt_trichotomy (f t) 0 with h₁ | h₁ | h₁
  · rw [max_eq_right h₁.le,zero_pow (by omega:m+1 ≠ 0),mul_zero,zero_mul]
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [h.continuousAt.eventually (Iio_mem_nhds h₁)] with r hr
    rw [max_eq_right (le_of_lt hr),zero_pow (by omega:m+2 ≠ 0)]
  · have hc:ContinuousAt (fun r => max (f r) 0 ^ (m+1)) t:=
      (h.continuousAt.max continuousAt_const).pow _
    have hs:= (hasDerivAt_iff_tendsto_slope.mp h).mul
      (hc.tendsto.mono_left (nhdsWithin_le_nhds:𝓝[≠] t ≤ 𝓝 t))
    rw [hasDerivAt_iff_tendsto_slope]
    simp only [h₁,max_self,zero_pow (by omega:m+1 ≠ 0),mul_zero,zero_mul] at hs ⊢
    refine hs.congr' (Eventually.of_forall fun r => ?_)
    simp only [slope_def_field,h₁,max_self,zero_pow (by omega:m+2 ≠ 0),sub_zero]
    rcases le_total (f r) 0 with hr | hr
    · simp [max_eq_right hr]
    · rw [max_eq_left hr,pow_succ _ (m+1)]
      ring
  · rw [max_eq_left h₁.le]
    apply (h.pow (m+2)).congr_of_eventuallyEq
    filter_upwards [h.continuousAt.eventually (Ioi_mem_nhds h₁)] with r hr
    rw [max_eq_left (le_of_lt hr),Pi.pow_apply]

private def v₂ (x y:ℝ):= (2*x*y - y^2 + max (y-x) 0 ^ 2) / 2
private def v₃ (x y:ℝ):=
  (6*x*y^2 - 3*y^3 + 4*max (y-x) 0 ^ 3 - max (y-2*x) 0 ^ 3) / 24

def v₄ (x y:ℝ):=
  (24*x*y^3 - 11*y^4 + 18*max (y-x) 0 ^ 4 - 9*max (y-2*x) 0 ^ 4 +
    2*max (y-3*x) 0 ^ 4) / 864

private def raw₅ (x y:ℝ):=
  (60*x*y^4 - 25*y^5 + 48*max (y-x) 0 ^ 5 - 36*max (y-2*x) 0 ^ 5 +
    16*max (y-3*x) 0 ^ 5 - 3*max (y-4*x) 0 ^ 5) / 34560

def v₅ (x y:ℝ):=
  (60*x*max y 0 ^ 4 - 25*max y 0 ^ 5 + 48*max (y-x) 0 ^ 5 -
    36*max (y-2*x) 0 ^ 5 + 16*max (y-3*x) 0 ^ 5 - 3*max (y-4*x) 0 ^ 5) / 34560

private theorem d₂ (x y t:ℝ) :
    HasDerivAt (fun r => -v₂ (x-r) (y-1*r)) (x-t) t:=by
  have hx:= (hasDerivAt_id' t).const_sub x
  have hy:= ((hasDerivAt_id' t).const_mul 1).const_sub y
  unfold v₂
  convert (((((hx.const_mul 2).mul hy).sub (hy.pow 2)).add
    (wall (hy.sub hx) 0)).div_const 2).neg using 1
  norm_num <;> ring

private theorem d₃ (x y t:ℝ) :
    HasDerivAt (fun r => -v₃ (x-r) (y-2*r)) (v₂ (x-t) (y-2*t)) t:=by
  have hx:= (hasDerivAt_id' t).const_sub x
  have hy:= ((hasDerivAt_id' t).const_mul 2).const_sub y
  have w₁:=wall (hy.sub hx) 1
  have w₂:=wall (hy.sub (hx.const_mul 2)) 1
  unfold v₃ v₂
  convert ((((((hx.const_mul 6).mul (hy.pow 2)).sub ((hy.pow 3).const_mul 3)).add
    (w₁.const_mul 4)).sub w₂).div_const 24).neg using 1
  norm_num <;> ring

private theorem d₄ (x y t:ℝ) :
    HasDerivAt (fun r => -v₄ (x-r) (y-3*r)) (v₃ (x-t) (y-3*t)) t:=by
  have hx:= (hasDerivAt_id' t).const_sub x
  have hy:= ((hasDerivAt_id' t).const_mul 3).const_sub y
  have w₁:=wall (hy.sub hx) 2
  have w₂:=wall (hy.sub (hx.const_mul 2)) 2
  have w₃:=wall (hy.sub (hx.const_mul 3)) 2
  unfold v₄ v₃
  convert (((((((hx.const_mul 24).mul (hy.pow 3)).sub ((hy.pow 4).const_mul 11)).add
    (w₁.const_mul 18)).sub (w₂.const_mul 9)).add (w₃.const_mul 2)).div_const 864).neg using 1
  norm_num <;> ring

private theorem d₅ (x y t:ℝ) :
    HasDerivAt (fun r => -raw₅ (x-r) (y-4*r)) (v₄ (x-t) (y-4*t)) t:=by
  have hx:= (hasDerivAt_id' t).const_sub x
  have hy:= ((hasDerivAt_id' t).const_mul 4).const_sub y
  have w₁:=wall (hy.sub hx) 3
  have w₂:=wall (hy.sub (hx.const_mul 2)) 3
  have w₃:=wall (hy.sub (hx.const_mul 3)) 3
  have w₄:=wall (hy.sub (hx.const_mul 4)) 3
  unfold raw₅ v₄
  convert ((((((((hx.const_mul 60).mul (hy.pow 4)).sub ((hy.pow 5).const_mul 25)).add
    (w₁.const_mul 48)).sub (w₂.const_mul 36)).add (w₃.const_mul 16)).sub
    (w₄.const_mul 3)).div_const 34560).neg using 1
  norm_num <;> ring

private theorem boundary {g:ℝ → ℝ → ℝ} (hx: ∀ y,0 ≤ y → g 0 y = 0)
    (hy: ∀ x,0 ≤ x → g x 0 = 0) {s:ℝ} (hs:0 < s) (x y:ℝ) :
    let u:=min x (min x (y / s))
    g x (y) - g (x-u) (y-s*u) = g x y:=by
  dsimp only
  rw [← min_assoc,min_self]
  rcases le_total x (y / s) with h | h
  · rw [min_eq_left h,sub_self,hx,sub_zero]
    rw [mul_comm]
    exact sub_nonneg.mpr ((le_div_iff₀ hs).mp h)
  · rw [min_eq_right h,mul_div_cancel₀ _ hs.ne',sub_self,hy _ (sub_nonneg.mpr h),sub_zero]

private theorem one_size (x y:ℝ) (hx:0 ≤ x) (hy:0 ≤ y) :
    Size (region 1 x y) x:=by
  let e:=MeasurableEquiv.funUnique (Fin 1) ℝ
  have he:MeasurePreserving e:=volume_preserving_funUnique (Fin 1) ℝ
  have hs:region 1 x y = e ⁻¹' Icc 0 x:=by
    ext a
    change a ∈ region 1 x y ↔ 0 ≤ a 0 ∧ a 0 ≤ x
    have hz (i:Fin 1):i = 0:=Subsingleton.elim _ _
    simp [region,hz,hy]
  refine ⟨?_,hx⟩
  rw [hs,← e.map_apply,he.map_eq,Real.volume_Icc,sub_zero]

private theorem two_size (x y:ℝ) (hx:0 ≤ x) (hy:0 ≤ y) :
    Size (region 2 x y) (v₂ x y):=by
  rw [fullCap 1]
  have h:=step (n:=1) (by decide) hx hy hx (f:=fun a _ => a) (g:=v₂) one_size
    (by fun_prop) (by simpa only [Nat.cast_one] using d₂ x y)
  dsimp only at h
  rw [boundary (g:=v₂) (s:= ((1:ℕ):ℝ))
    (fun b hb => by simp [v₂,max_eq_left hb])
    (fun a ha => by simp [v₂,max_eq_right (neg_nonpos.mpr ha)]) (by positivity) x y] at h
  exact h

private theorem three_size (x y:ℝ) (hx:0 ≤ x) (hy:0 ≤ y) :
    Size (region 3 x y) (v₃ x y):=by
  rw [fullCap 2]
  have h:=step (n:=2) (by decide) hx hy hx (f:=v₂) (g:=v₃) two_size
    (by unfold v₂; fun_prop) (by simpa only [Nat.cast_ofNat] using d₃ x y)
  dsimp only at h
  have a (b:ℝ) (hb:0 ≤ b):v₃ 0 b = 0:=by
    simp [v₃,max_eq_left hb] <;> ring
  have b (a:ℝ) (ha:0 ≤ a):v₃ a 0 = 0:=by
    unfold v₃
    rw [max_eq_right (by linarith:0-a ≤ 0),max_eq_right (by linarith:0-2*a ≤ 0)]
    ring
  rw [boundary a b (s:= ((2:ℕ):ℝ)) (by positivity) x y] at h
  exact h

private theorem four_size (x y:ℝ) (hx:0 ≤ x) (hy:0 ≤ y) :
    Size (region 4 x y) (v₄ x y):=by
  rw [fullCap 3]
  have h:=step (n:=3) (by decide) hx hy hx (f:=v₃) (g:=v₄) three_size
    (by unfold v₃; fun_prop) (by simpa only [Nat.cast_ofNat] using d₄ x y)
  dsimp only at h
  have a (b:ℝ) (hb:0 ≤ b):v₄ 0 b = 0:=by
    simp [v₄,max_eq_left hb] <;> ring
  have b (a:ℝ) (ha:0 ≤ a):v₄ a 0 = 0:=by
    unfold v₄
    rw [max_eq_right (by linarith:0-a ≤ 0),max_eq_right (by linarith:0-2*a ≤ 0),
      max_eq_right (by linarith:0-3*a ≤ 0)]
    ring
  rw [boundary a b (s:= ((3:ℕ):ℝ)) (by positivity) x y] at h
  exact h

private theorem five_size (x y z:ℝ) (hy:0 ≤ y) (hz:0 ≤ z) (hzx:z ≤ x) :
    Size (capped 4 x y z) (v₅ x y - v₅ (x-z) (y-4*z)):=by
  have h:=step (n:=4) (by decide) (hz.trans hzx) hy hz (f:=v₄) (g:=raw₅)
    four_size (by unfold v₄; fun_prop) (by simpa only [Nat.cast_ofNat] using d₅ x y)
  dsimp only at h
  have eq (a b:ℝ) (hb:0 ≤ b):v₅ a b = raw₅ a b:=by
    simp only [v₅,raw₅,max_eq_left hb]
  rw [eq x y hy]
  rw [Nat.cast_ofNat,← min_assoc,min_eq_left hzx] at h
  rcases le_total z (y / 4) with h₁ | h₁
  · rw [min_eq_left h₁] at h
    rw [eq _ _ (by linarith)]
    exact h
  · have vn (a b:ℝ) (ha:0 ≤ a) (hb:b ≤ 0):v₅ a b = 0:=by
      unfold v₅
      rw [max_eq_right hb,max_eq_right (by linarith:b-a ≤ 0),
        max_eq_right (by linarith:b-2*a ≤ 0),max_eq_right (by linarith:b-3*a ≤ 0),
        max_eq_right (by linarith:b-4*a ≤ 0)]
      ring
    rw [min_eq_right h₁,show y-4*(y/4) = 0 by ring,← eq _ _ le_rfl,
      vn _ _ (by linarith) le_rfl] at h
    rw [vn _ _ (by linarith:0 ≤ x-z) (by linarith)]
    exact h

/-- Ordinary four-dimensional volume, including y = x, 2x, 3x. -/
theorem four_volume (a:Caps 2):four.vol a = v₄ (a 0) (a 1):=by
  have hr:four.body a = region 4 (a 0) (a 1):=by
    ext u
    simp [Weights.body,four,region,Fin.forall_fin_two]
  obtain ⟨he,hp⟩:=four_size (a 0) (a 1) (by positivity) (by positivity)
  rw [Weights.vol,hr,he,ENNReal.toReal_ofReal hp]

/-- The fifth jet has its own cap. All graph slots satisfy z ≤ x.
The formula continues to apply when the fifth-jet constraint is redundant. -/
theorem five_volume (a:Caps 3) (h:a 2 ≤ a 0) :
    five.vol a = v₅ (a 0) (a 1) - v₅ ((a 0:ℝ) - a 2) ((a 1:ℝ) - 4*a 2):=by
  have hr:five.body a = capped 4 (a 0) (a 1) (a 2):=by
    ext u
    have he: (∑ i:Fin 5,u i * (((Pi.single (4:Fin 5) (1:ℕ):Fin 5 → ℕ) i:ℕ):ℝ)) =
        u (Fin.last 4):=by
      norm_num [Fin.sum_univ_five,Pi.single_apply,Fin.last]
    have all3 (p:Fin 3 → Prop): (∀ i,p i) ↔ p 0 ∧ p 1 ∧ p 2:=by
      refine ⟨fun h => ⟨h 0,h 1,h 2⟩,?_⟩
      rintro ⟨h₀,h₁,h₂⟩ i
      fin_cases i <;> assumption
    simp only [Weights.body,Set.mem_setOf_eq,all3,five,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,capped,region,
      Pi.one_apply,Nat.cast_one,mul_one,and_assoc]
    rw [← he] <;> rfl
  obtain ⟨he,hp⟩:=five_size (a 0) (a 1) (a 2) (by positivity) (by positivity)
    (by exact_mod_cast h)
  rw [Weights.vol,hr,he,ENNReal.toReal_ofReal hp]


end
end Koala6979.Proof04
