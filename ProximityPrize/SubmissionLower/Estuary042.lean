-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Estuary041

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/- LinnSample71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LinnFlow71
open Geometry Geometry.Linn71 MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol LakeRidge71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k n : ℕ} {z : K}
abbrev At := J → Generic
abbrev Forms := MvPolynomial J Generic
abbrev Series := MvPolynomial J (Polynomial K)
abbrev ProductRing := MvPolynomial Corners Generic
abbrev wt : J → ℕ := fun _ => 1200
def rate (d : ℕ) := if 3 ≤ d then 146900 * 300 else 230400 * 300
abbrev whereJet (g : Decoders) (z : K) : At := atJet (k:=3) g z
theorem pos (i : J) : 0 < wt i := by change 0 < 1200; decide
theorem wchar (i : J) : (wt i : Generic) ≠ 0 :=
  fun hz => Nat.not_dvd_of_pos_of_lt (pos i) (by decide : 1200 < 2130706433)
    ((CharP.cast_eq_zero_iff _ 2130706433 _).mp hz)
theorem lift_cost {p : Forms} {e f : ℕ}
    (hd : WeightCap (fun _ => 1) e p) (hi : WeightCap Fin.val f p)
    (h₁ : 1200*e ≤ 16*n) (h₂ : 1200*f ≤ 6*n) (c : At) :
    ∃ Q : ProductRing, Q.totalDegree ≤ n ∧ tile Q = pull wt c p := by
  apply tile_lift
  · exact (WeightCap.power (a:=fun _ => 1) (t:=wt) (hd.scale 1200) c).mono h₁
  · exact (WeightCap.power (a:=Fin.val) (t:=wt) (hi.scale 1200) c).mono h₂
structure Grid (g : Decoders) (t : Finset K) where
  c : At
  T : Finset At
  P : Ideal ProductRing
  dense : Concentrated (rate (dim P)) (T.image tilePoint) P
  projected : ∀ x ∈ T, ∃ z ∈ t, Geometry.project wt c x = whereJet g z
theorem grid (hg : Pond71 r g t a) (hs : u ⊆ t)
    (hl : 174740000000000000 ≤ u.card) {f : Series}
    (hn : f ≠ 0) (ht : f.totalDegree ≤ 9) (hi : WeightCap Fin.val 5 f)
    (hv : ∀ z ∈ u, eval (jet g z) f = 0) :
    Nonempty (Grid g u) := by
  obtain ⟨c,T,hT,hproj⟩ := full_fibres pos wchar (u.image (whereJet g))
  rw [card_image_of_injOn ((LakeRidge71.injective hg.toPacket).mono
    (show (u:Set K) ⊆ (t:Set K) from fun _ hx => hs hx))] at hT
  let p : ℕ → ℚ := fun i => allowance rate i
  have hr (i : ℕ) : 0 < rate i := by unfold rate;split <;> decide
  have hp (i : ℕ) : 0 < p i := by unfold p;exact_mod_cast allowance_pos rate hr i
  have hc : allowance rate 3 * 1720800 < T.card := by
    rw [hT]
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right (∏ i, wt i) hl)
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
    decide +kernel
  let F := pull wt c (MvPolynomial.map toGeneric f)
  have hF : F ≠ 0 :=
    (map_ne_zero_iff _ (pull_injective _ pos _)).mpr
      ((map_ne_zero_iff _ (MvPolynomial.map_injective _ injGeneric)).mpr hn)
  have h₁ : WeightCap (fun _ => 1) 10800 F :=
    WeightCap.power (a:=fun _ => 1) (t:=wt) (((WeightCap.of_total ht).mapped toGeneric).scale 1200) c
  have h₂ : WeightCap Fin.val 6000 F :=
    WeightCap.power (a:=Fin.val) (t:=wt) ((hi.mapped toGeneric).scale 1200) c
  have hf : ∀ x ∈ T, eval x F = 0 := by
    intro x hx
    obtain ⟨z,hz,hx'⟩ := mem_image.mp (hproj x hx)
    rw [show F = _ from rfl,eval_pull,←hx']
    exact (to_curve g z f).trans (by rw [hv z hz,map_zero])
  obtain ⟨P,hcl,_⟩ := surface_choose (T:=T) (p:=p) hF h₁ h₂ hf (by simp [p,allowance]) hp
    (by unfold p;exact_mod_cast hc)
  have hv : Concentrated (rate (dim P)) (T.image tilePoint) P := by
    refine ⟨p,hp,?_,hcl⟩
    change (allowance rate (dim P - 1) : ℚ) * rate (dim P) ≤ allowance rate (dim P)
    suffices hh : allowance rate (dim P - 1) * rate (dim P) = allowance rate (dim P)
      by exact_mod_cast hh.le
    conv => rhs; rw [← Nat.sub_add_cancel hcl.positive,allowance,Nat.sub_add_cancel hcl.positive]
  refine ⟨⟨c,T,P,hv,?_⟩⟩
  intro x hx
  obtain ⟨z,hz,he⟩ := mem_image.mp (hproj x hx)
  exact ⟨z,hz,he.symm⟩
end Koala73.Slices.Orbit.LinnFlow71
end
end

/- LinnGrid71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LinnFlow71
open Geometry Geometry.Linn71 MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol LakeRidge71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k n : ℕ} {z : K}
namespace Grid
variable (V : Grid g t)
abbrev population := V.T.image (tilePoint)
abbrev sample := sites V.population V.P
def labels : Finset K := t.filter fun z =>
  ∃ x, tilePoint x ∈ V.sample ∧ Geometry.project wt V.c x = whereJet g z
theorem sub : V.labels ⊆ t := filter_subset _ _
theorem labelled (y : Corners → Generic) (hy : y ∈ V.sample) :
    ∃ z ∈ V.labels, ∃ x, y = tilePoint x ∧ Geometry.project wt V.c x = whereJet g z := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp hy).1
  obtain ⟨z,hz,hp⟩ := V.projected x hx
  exact ⟨z,mem_filter.mpr ⟨hz,x,hy,hp⟩,x,rfl,hp⟩
include V in
theorem large : ((16:ℕ) : ℚ) < (rate (dim V.P) : ℚ) := by unfold rate;split <;> norm_num
include V in
theorem one_lt : 1 < (rate (dim V.P) : ℚ) := by unfold rate;split <;> norm_num
include V in
theorem pay_pos : 0 < (rate (dim V.P) : ℚ) := by unfold rate;split <;> norm_num
theorem inhabited : V.labels.Nonempty := by
  obtain ⟨x,hx⟩ := V.dense.samples V.pay_pos
  obtain ⟨z,hz,_⟩ := V.labelled x hx
  exact ⟨z,hz⟩
def floor : Ideal (Forms) := V.P.comap (pushTile)
def locus : Ideal (Forms) := downstairs wt V.c V.floor
variable {p : Forms}
theorem on {z : K} (hp : p ∈ V.locus) (hz : z ∈ V.labels) :
    eval (whereJet g z) p = 0 := by
  obtain ⟨x,hx,he⟩ := (mem_filter.mp hz).2
  have hv := (mem_filter.mp hx).2 _ (show pushTile (pull wt V.c p) ∈ V.P from hp)
  rwa [aeval_eq_eval,tile_back,eval_pull,he] at hv
theorem identity (ht : WeightCap (fun _ => 1) 9 p) (hi : WeightCap Fin.val 5 p)  (hv : ∀ z ∈ V.labels, eval (whereJet g z) p = 0) : p ∈ V.locus := by
  obtain ⟨Q,hQ,hq⟩ := lift_cost (n:=1000) ht hi (by decide) (by decide) V.c
  have hm : Q ∈ V.P := by
    refine V.dense.impose V.pay_pos (by decide : 0 < 1) ?_ ?_
    · intro y hy
      obtain ⟨z,hz,x,rfl,hx⟩ := V.labelled y hy
      rw [thick_one,aeval_eq_eval,tile_eval,hq,eval_pull,hx,hv z hz]
    · rw [Nat.cast_one,mul_one]; exact_mod_cast hQ.trans_lt (show 1000 < rate (dim V.P) by unfold rate;split <;> decide)
  have hm' := tile_mod V.dense V.one_lt V.large Q
  rw [hq] at hm'
  change pushTile (pull wt V.c p) ∈ V.P
  simpa only [sub_sub_cancel] using V.P.sub_mem hm hm'
theorem dim_locus : dim V.locus = dim V.P := by
  rw [locus,down_dim _ pos]
  let g : Forms ⧸ V.floor →ₐ[Generic] ProductRing ⧸ V.P :=
    Ideal.quotientMapₐ V.P (pushTile) le_rfl
  have hg (p : Forms) : g (Ideal.Quotient.mk V.floor p) =
      Ideal.Quotient.mk V.P (pushTile p) := rfl
  apply (natDegree_affineHilbertPolynomial_eq_of_finite_of_injective g _ _).symm
  · apply RingHom.Finite.of_surjective
    intro a
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨Ideal.Quotient.mk V.floor (tile P),?_⟩
    exact (Ideal.Quotient.eq.mpr (tile_mod V.dense V.one_lt V.large P)).symm
  · intro a b hab
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [hg,hg,Ideal.Quotient.eq] at hab
    rw [Ideal.Quotient.eq]
    change pushTile (u-v) ∈ V.P
    rwa [map_sub]
theorem different (y : K) : ∃ z ∈ V.labels, g z ≠ g y := by
  by_contra! hn
  have hv : 0 < dim V.locus := V.dense.positive.trans_eq V.dim_locus.symm
  obtain ⟨i,hi⟩ := Screen.varying hv (whereJet g)
  apply hi y
  apply V.identity
  · exact ((WeightCap.var _).mono (by decide)).sub ((WeightCap.const _).mono (by decide))
  · exact ((WeightCap.var _).mono (show i.val ≤ 5 by omega)).sub
      ((WeightCap.const _).mono (by decide))
  intro z hz
  have he : whereJet g z = whereJet g y := by
    funext l; simp [whereJet,atJet,jet,hn z hz]
  rw [map_sub,eval_X,eval_C,he,sub_self]
end Grid
end Koala73.Slices.Orbit.LinnFlow71
end
end

/- LinnMotion71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LinnFlow71
open Geometry Geometry.Linn71 MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol LakeRidge71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k n : ℕ} {z : K}
open Motion
def axis : Bool → J → ℕ
  | false => fun _ => 1
  | true => Fin.val
def pace : Bool → ℕ
  | false => 8
  | true => 3
def rise : Bool → ℕ
  | false => 0
  | true => 1
abbrev top : J := Fin.last 3
structure Equation (p : Series) : Prop where
  degree : p.totalDegree ≤ 9
  index : WeightCap Fin.val 5 p
  bare : pderiv top (pderiv top p) = 0
variable {p : Series}
namespace Equation
variable (h : Equation p)
theorem move (i : Bool) (j : J) :
    WeightCap (axis i) (axis i j+rise i) (stride top j) := by
  rw [stride]
  split
  · refine ((WeightCap.var (w:=axis i) _).scal _).mono ?_
    cases i <;> simp [axis,rise]
  exact WeightCap.zero
theorem shift (i : Bool) {q : Series} (hc : WeightCap (axis i) n q) :
    WeightCap (axis i) (n+rise i) (along (stride top) q) := by
  apply ((hc.via (dotC_support q)).mono (Nat.le_add_right ..)).add
  apply WeightCap.sum
  intro j _
  exact hc.pd_mul j (move i j)
include h in
theorem den (i : Bool) :
    WeightCap (axis i) (pace i - rise i) (pderiv top p) := by
  cases i
  · exact (WeightCap.of_total h.degree).pd top
  · exact h.index.pd top
include h in
theorem num (i : Bool) :
    WeightCap (axis i) (axis i top + pace i - rise i) p := by
  cases i
  · exact WeightCap.of_total h.degree
  · exact h.index
def field (h : Equation p) (i : Bool) : Motion (axis i) (pace i) K where
  base := pderiv top p
  drift := along (stride top) (pderiv top p)
  vector := Motion.topStep top (stride top) p
  low := (h.den i).mono (Nat.sub_le ..)
  low' := (shift i (h.den i)).mono (by cases i <;> decide)
  steps := by
    intro j
    rw [Motion.topStep]
    split
    next he =>
      subst j
      exact (shift i (h.num i)).neg.mono (by cases i <;> decide)
    · exact ((move i j).mul (h.den i)).mono (by cases i <;> simp [rise,pace])
theorem path (h : Equation p) (he : eval (jet g z) p = 0) :
    (h.field false).Path (jet g z) := by
  let i := top
  let x := jet g z (k:=3)
  let v := stride i
  have hi : v i = 0 := stride_zero i
  have hs : ∀ j, j ≠ i → eval x (v j) = Polynomial.derivative (x j) := by
    have hcurve : curve i g z = x := by
      funext j
      unfold curve
      rw [ite_eq_left (show j.val ≤ i.val from Nat.le_of_lt_succ j.isLt)]
    rw [← hcurve]
    exact stride_eval i g z
  have hz : eval x p = 0 := he
  constructor
  · change eval x (along v (pderiv i p)) = Polynomial.derivative (eval x (pderiv i p))
    let u := fun t => (C (Polynomial.derivative (x t)) : Series)
    have he := along_eval u x (by simp [u]) (pderiv i p)
    rw [←he,along,along,map_add,map_add,map_sum,map_sum]
    apply congrArg (_ + ·)
    refine sum_congr rfl fun j _ => ?_
    by_cases hx : j = i
    · rw [hx,show pderiv i (pderiv i p) = 0 from h.bare,zero_mul,zero_mul]
    rw [map_mul,map_mul,hs j hx]
    simp [u]
  intro j
  change eval x (topStep i v p j) = eval x (pderiv i p) * _
  rw [topStep]
  split
  next hu =>
    subst j
    let u := fun t => (C (Polynomial.derivative (x t)) : Series)
    have he := along_eval u x (by simp [u]) p
    rw [hz,map_zero,along,map_add,map_sum] at he
    rw [map_neg,along,map_add,map_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at he ⊢
    have hsum : (∑ j ∈ univ.erase i, eval x (pderiv j p * v j)) =
        ∑ j ∈ univ.erase i, eval x (pderiv j p * u j) := by
      refine sum_congr rfl fun j hj => ?_
      rw [map_mul,map_mul,hs _ (mem_erase.mp hj).1]
      simp [u]
    rw [hi,mul_zero,map_zero,zero_add,hsum]
    rw [map_mul,show eval x (u i) = Polynomial.derivative (x i) by simp [u]] at he
    linear_combination -he
  next hn => rw [map_mul,hs _ hn,mul_comm]
end Equation
end Koala73.Slices.Orbit.LinnFlow71
end
end

/- LinnRead71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LinnFlow71
open Geometry Geometry.Linn71 MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol LakeRidge71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k n : ℕ} {z : K}
variable {p : Series}
namespace Equation
variable (h : Equation p)
open Screen TarnScreen71
def reader (j : ℕ) : Forms :=
  C (toGeneric (Polynomial.C (j.factorial : K)⁻¹)) *
    LakeRidge71.gen ((h.field false).follow (MvPolynomial.X 0) j)
theorem free (j : ℕ) (i : Bool) :
    (h.field false).follow (MvPolynomial.X 0) j = (h.field i).follow (MvPolynomial.X 0) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Motion.follow,Motion.follow,ih];rfl
theorem read_cost (j : ℕ) (i : Bool) :
    WeightCap (axis i) (1+j*pace i) (h.reader j) := by
  rw [reader,h.free j i]
  exact (((h.field i).follow_bound (m:=1) ((WeightCap.var _).mono (by cases i <;> decide)) j).mapped _).scal _
theorem read_path (he : eval (jet g z) p = 0) (j : ℕ) (hj : j ≤ 131500) :
    eval (whereJet g z) (h.reader j) =
      eval (whereJet g z) (LakeRidge71.gen (pderiv top p)) ^ j * toGeneric (Polynomial.hasseDeriv j (g z)) := by
  rw [whereJet,reader,map_mul,eval_C,LakeRidge71.to_curve,Motion.follow_apply _ (h.path he),eval_X,jet0,LakeRidge71.to_curve,
    ←hasse_from_iterate (Early.fac7 (hj.trans_lt (by decide))),map_mul,map_pow,map_mul]
  unfold field
  ring
theorem costed (c : At) (l : Slots71) :
    ∃ Q : ProductRing, Q.totalDegree ≤ width71 3000 600 l ∧
      tile Q = pull wt c (pack71 (LakeRidge71.gen (pderiv top p)) h.reader l) := by
  cases l with
  | none =>
    exact lift_cost ((h.den false).mapped _) ((h.den true).mapped _) (by decide) (by decide) c
  | some l =>
    exact lift_cost (h.read_cost l.val false) (h.read_cost l.val true)
      (by simp only [pace,width71];omega) (by simp only [pace,width71];omega) c
theorem bound (h : Equation p) (hg : Pond71 r g t a) (hd : a ≤ 131500) (hs : u ⊆ t)
    (ha : pderiv 2 (pderiv 3 p) ≠ 0) (hv : ∀ z ∈ u, eval (jet g z) p = 0)
    (hn : ∀ z ∈ u, eval (jet g z) (pderiv top p) ≠ 0) :
    u.card < 174740000000000000 := by
  by_contra! hl
  have hp : p ≠ 0 := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < u.card by omega)
    intro hx
    apply hn z hz
    rw [hx,map_zero,map_zero]
  obtain ⟨V⟩ := grid hg hs hl hp h.degree h.index hv
  have hc : OnCurve (whereJet g) g V.labels (LakeRidge71.gen (pderiv top p)) h.reader 131500 :=
    fun z hz _ hj => h.read_path (hv z (V.sub hz)) _ hj
  choose F hf he using fun l => h.costed V.c l
  have hx (y : At) (z : K) (hy : Geometry.project wt V.c y = whereJet g z) (l : Slots71) :
      eval (tilePoint y) (F l) = coords71 (whereJet g) (LakeRidge71.gen (pderiv top p)) h.reader z l := by
    rw [tile_eval,he,eval_pull,hy]
    rfl
  have h₁ (z : K) (hz : z ∈ V.labels) : eval (whereJet g z) (LakeRidge71.gen (pderiv top p)) ≠ 0 := by
    rw [whereJet,LakeRidge71.to_curve]
    exact (map_ne_zero_iff _ injGeneric).mpr (hn z (V.sub hz))
  have h₂ (y : K) : ∃ z ∈ sees (whereJet g) (LakeRidge71.gen (pderiv top p)) V.labels, g z ≠ g y := by
    obtain ⟨z,hz,hne⟩ := V.different y
    exact ⟨z,mem_filter.mpr ⟨hz,h₁ z hz⟩,hne⟩
  have h₃ (v : Corners → Generic) (hh : v ∈ V.sample) : ∃ z ∈ V.labels, ∀ l,
      eval v (F l) = coords71 (whereJet g) (LakeRidge71.gen (pderiv top p)) h.reader z l := by
    obtain ⟨z,hz,y,rfl,hy⟩ := V.labelled v hh
    exact ⟨z,hz,hx y z hy⟩
  have h₄ (z : K) (hz : z ∈ V.labels) : ∃ v ∈ V.sample, ∀ l,
      eval v (F l) = coords71 (whereJet g) (LakeRidge71.gen (pderiv top p)) h.reader z l := by
    obtain ⟨y,hy,hy'⟩ := (mem_filter.mp hz).2
    exact ⟨_,hy,hx y z hy'⟩
  by_cases hdim : 3 ≤ dim V.P
  · let κ : Soundings.Wide →+* ProductRing := pushTile.toRingHom.comp (pull wt V.c).toRingHom
    have hκ (q : Generic) : κ (C q) = C q := by simp [κ,pull,pushTile]
    have hP : 3 ≤ dim V.locus := by rw [V.dim_locus];exact hdim
    have hh : Soundings.lift4 p ∈ V.locus := by
      apply V.identity ((WeightCap.of_total h.degree).mapped _) (h.index.mapped _)
      intro z hz
      rw [show Soundings.lift4 p = LakeRidge71.gen p from rfl,whereJet,LakeRidge71.to_curve,
        hv z (V.sub hz),map_zero]
    have hn' : LakeRidge71.gen (pderiv top p) ∉ V.locus := by
      obtain ⟨z,hz⟩ := V.inhabited
      exact fun hq => h₁ z hz (V.on hq hz)
    have hM (i : Slots71) : F i - κ (pack71 (LakeRidge71.gen (pderiv top p)) h.reader i) ∈ V.P := by
      have hh := tile_mod V.dense V.one_lt V.large (F i)
      rw [he] at hh
      exact hh
    have sh : Soundings.Shape (h.field false) p := ⟨rfl,rfl,rfl,h.bare⟩
    exact Soundings.inlet_mixed hg hd hs (by omega) (h.degree.trans (by decide)) h.index hv ha sh V.sub
      hc (s:=300) (by decide) (by decide : 3000 ≤ 12*300) (by decide : 600 ≤ 2*300)
      h₂ V.dense (by norm_num [rate,hdim]) hf h₃ h₄ h₁ κ hκ hP hh hn' hM
  exact by_lift71 hg.toPacket hd hg.full (V.sub.trans hs) hc (s:=300) (by decide)
    (by decide : 3000 ≤ 10*300) (by decide : 600 ≤ 2*300) h₂ V.dense
    (by norm_num [rate,hdim]) hf h₃ h₄
end Equation
end Koala73.Slices.Orbit.LinnFlow71
end
end

/- LinnMixed71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LinnFlow71
open Geometry Geometry.Linn71 MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol LakeRidge71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k n : ℕ} {z : K}
variable {f : LakeCove71.Quad}
theorem regular_count (hg : Pond71 r g t a) (hd : a ≤ 131500)
    (hs : u ⊆ t) (ht : f.totalDegree ≤ 9) (hw : WeightCap Fin.val 5 f)
    (ha : pderiv 3 f ≠ 0) :
    (u.filter fun z => eval (jet g z) (pderiv 3 f) = 0).card < 72000000000000 := by
  let v := u.filter fun z => eval (jet g z) (pderiv 3 f) = 0
  have hs' : v ⊆ u := filter_subset _ _
  change v.card < _
  by_contra! hn
  have hp : (pderiv 3 f).totalDegree ≤ 8 := LakeCove71.total ((WeightCap.of_total ht).pd 3)
  have hw' : WeightCap Fin.val 2 (pderiv 3 f) := hw.pd 3
  have hx := LakeCove71.low_index (hp.trans_lt (by decide)) hw'
    (show 2 < (3 : Fin 4).val by decide)
  have hzero : LakeCove71.shrink (pderiv 3 f) = 0 := by
    apply sparseOn hg (hs'.trans hs) hd (edge_room hn)
      (by decide) (weight_limit_at (LakeCove71.shrink_degree hp)
        (LakeCove71.shrink_weight hw') (by decide))
    intro z hz
    exact (LakeCove71.shrink_eval hx g z).trans (mem_filter.mp hz).2
  apply ha
  rw [← LakeCove71.unshrink hx,hzero,map_zero]
theorem mixed (hg : Pond71 r g t a) (hd : a ≤ 131500)
    (hs : u ⊆ t) (hl : 174812000000000000 ≤ u.card)
    (ht : f.totalDegree ≤ 9) (hw : WeightCap Fin.val 5 f)
    (hv : ∀ z ∈ u, eval (jet g z) f = 0) : pderiv 2 (pderiv 3 f) = 0 := by
  by_contra ha
  have hn : pderiv 3 f ≠ 0 := fun he => ha (by rw [he,map_zero])
  have hp : (pderiv 3 f).totalDegree ≤ 8 := LakeCove71.total ((WeightCap.of_total ht).pd 3)
  have hw' : WeightCap Fin.val 2 (pderiv 3 f) := hw.pd 3
  have hx := LakeCove71.low_index (hp.trans_lt (by decide)) hw'
    (show 2 < (3 : Fin 4).val by decide)
  have law : Equation f := ⟨ht,hw,pderiv_eq_zero_of_notMem_vars hx⟩
  let v := u.filter fun z => eval (jet g z) (pderiv 3 f) = 0
  have hs' : v ⊆ u := filter_subset _ _
  have hh : v.card < 72000000000000 := regular_count hg hd hs ht hw hn
  have hbound := law.bound hg hd (show u \ v ⊆ t from sdiff_subset.trans hs) ha
    (fun z hz => hv z (mem_sdiff.mp hz).1) (fun z hz he =>
      (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,he⟩))
  rw [card_sdiff_of_subset hs'] at hbound
  omega
end Koala73.Slices.Orbit.LinnFlow71
end
end

/- BeckFull71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Beck71
open Geometry Geometry.Linn71 MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol LakeRidge71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k n : ℕ} {z : K}
variable {f : LakeCove71.Quad}
theorem ninth (hg : Pond71 r g t a) (hd : a ≤ 131500)
    (hs : u ⊆ t) (hl : 174812000000000000 ≤ u.card)
    (ht : f.totalDegree ≤ 9) (hw : WeightCap Fin.val 5 f)
    (hv : ∀ z ∈ u, eval (jet g z) f = 0) : f = 0 := by
  by_cases hj : (3 : Fin 4) ∈ f.vars
  · have hn : pderiv 3 f ≠ 0 := fun he => LakeCove71.absent (ht.trans_lt (by decide)) he hj
    have hw' : WeightCap Fin.val 2 (pderiv 3 f) := hw.pd _
    have ht' : (pderiv 3 f).totalDegree ≤ 8 := LakeCove71.total ((WeightCap.of_total ht).pd 3)
    have hx := LakeCove71.low_index (ht'.trans_lt (by decide)) hw' (show 2 < (3 : Fin 4).val by decide)
    have ha := LinnFlow71.mixed hg hd hs hl ht hw hv
    have hlast : (2 : Sail.J) ∉ (LakeCove71.shrink (pderiv 3 f)).vars := by
      intro hmem
      obtain ⟨i,hi,he⟩ := mem_image.mp (vars_rename LakeCove71.drop (pderiv 3 f) hmem)
      have he' : i = 2 := by fin_cases i <;> first | rfl | exact absurd he (by decide)
      subst i
      exact LakeCove71.absent (ht'.trans_lt (by decide)) ha hi
    obtain ⟨hp,he⟩ := LakeCove71.separate5 ht (by decide) hw (by decide) (by decide) hj
    have law : Equation _ _ := ⟨hp,hlast⟩
    let v := u.filter fun z => eval (jet g z) (pderiv 3 f) = 0
    have hs' : v ⊆ u := filter_subset _ _
    have hh : v.card < 72000000000000 := LinnFlow71.regular_count hg hd hs ht hw hn
    have hb := law.bound hg hd (show u \ v ⊆ t from sdiff_subset.trans hs)
      (fun z hz => he _ _ (hv z (mem_sdiff.mp hz).1))
      (fun z hz heq => (mem_sdiff.mp hz).2 (mem_filter.mpr
        ⟨(mem_sdiff.mp hz).1,(LakeCove71.shrink_eval hx g z).symm.trans heq⟩))
    rw [card_sdiff_of_subset hs'] at hb
    omega
  have he : LakeCove71.shrink f = 0 := by
    apply sparseOn hg hs (by omega) (LakeCove71.roomRest (by omega : 1000000000000000 ≤ u.card))
      (by decide) (weight_limit_at (LakeCove71.shrink_degree ht)
        (LakeCove71.shrink_weight hw) (by decide))
    intro z hz
    exact (LakeCove71.shrink_eval hj g z).trans (hv z hz)
  rw [← LakeCove71.unshrink hj,he,map_zero]
end Koala73.Slices.Orbit.Beck71
end
end

/- MossBudget71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Moss
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration Slab71 Module
open Slices Slices.Orbit Filtration.Third71 Pivot71.Tail
open scoped Polynomial Classical
variable {S T : Points} {t w q j k z y M R : ℕ} {h v : Forms}
variable {r : I → K}
def Fits (r : I → K) (S : Points) :=
  realized pins (fun i => pin (r i)) (toGeneric Polynomial.X) 131327 178469 S
attribute [local irreducible] srcCost low rows
theorem charge (hr : Fits r S) (hc : Cut S T t w q h)
    (hh : Block k T v) (hz : z ≤ weightedTotalDegree Fin.val v) (hy : y ≤ v.totalDegree)
    (hm : M≤1800) (hl : rows t w q k z y M ≤ 858649451461119)
    (he : ∀ p : Forms, cap 3300 7649 p → (∀ x ∈ S, p ∈ thick x (M+1)) → p = 0) :
    False := by
  let f : ℕ → ℕ := fun i => if i < M then cost t w q k z y i else 0
  have eq : ∑ i ∈ range M, f i = rows t w q k z y M := by
    rw [rows_eq]
    exact sum_congr rfl (fun i hi => ite_eq_left (mem_range.mp hi))
  unfold Fits at hr
  have hb : srcCost 3 3300 7649 1018701052 131327 ≤
      262144 * 9696529893469012 + 47142 * rows t w q k z y M := by
    apply le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ Tuned.reduced) _)
    have hn : Fintype.card I = 262144 := IRSProfile.card_index
    rw [←hn,←eq]
    have cut := Pivot71.Tail.budget (x:=pins) (a:=toGeneric Polynomial.X) (m:=5708) (W:=3300) (B:=7649) (D:=131327) (E:=1018701052) (M:=M) (g:=47142) (y:=fun i => pin (r i)) pins_away f
    refine cut ?_ ?_
    case refine_2 => left; exact ite_eq_right (lt_irrefl M)
    intro i hi L hL
    have hp (p : Forms) := projected (x:=pins) (a:=toGeneric Polynomial.X) (p:=p) (W:=3300) (B:=7649) (m:=5708) (L:=L) (g:=47142) (t:=i) pins_away hr (by decide : 178469≤131327+47142)
      (by omega : L+1+47142*i≤5708*178469)
    by_cases h : i < M
    · rw [show f i = cost t w q k z y i from ite_eq_left h]
      exact hc.rank (by omega) hh hz hy (fun _ hu => hp _ hu)
    have hbot : (layer pins (fun i => pin (r i)) 3 5708 3300 7649 131327 (L+1)).map
        (face 3 (toGeneric Polynomial.X)).toLinearMap=⊥ := by
      apply eq_bot_iff.mpr
      intro p hp'
      have ht := hp _ hp'
      have heq := he p ht.1 (by rw [show M=i by omega]; exact ht.2)
      rw [heq];exact Submodule.zero_mem _
    rw [hbot,finrank_bot]
    exact Nat.zero_le _
  have hs := Tuned.source 131327 (by decide)
  omega
theorem deepCut (hc : Cut S T t w q h) (hr : Fits r S) (hm : M≤1800)
    (hl : rows t w q 0 0 0 M = R) (hx : R ≤ 858649451461119) :
    ∃ p : Forms, p≠0 ∧ cap (3300-(M+1-t)*w) (7649-(M+1-t)*q) p ∧
      ∀ x ∈ T, p ∈ thick x (M+1) := by
  by_contra! no
  refine charge hr hc (trivial_block T) (Nat.zero_le _) (Nat.zero_le _)
    hm (hl.trans_le hx) ?_
  intro p hp hv
  by_contra hn
  obtain ⟨f,hf,_,hb,hv'⟩ := hc.divide (by omega : M < 2130706433) hn hp hv
  obtain ⟨i,hi,hno⟩ := no f hf hb
  exact hno (hv' i hi)
theorem banCut (hr : Fits r S) (hc : Cut S T t w q h) (hh : Block k T v)
    (hm : M≤1800) (hst : 3300 < width t w k z M ∨ 7649 < width t q k y M)
    (hl : rows t w q k z y M = R) (hx : R ≤ 858649451461119)
    (hz : z ≤ weightedTotalDegree Fin.val v) (hy : y ≤ v.totalDegree) : False := by
  apply charge hr hc hh hz hy hm (hl.trans_le hx)
  intro p hp hv
  by_contra hn
  have hd := hc.both (by omega : M < 2130706433) hh hp hv
  obtain ⟨a,rfl⟩ := hd
  have hw := weight (t:=t) (k:=k) (j:=M) hc.block.1 hh.1 hc.wt hz
  have hq := weight (t:=t) (k:=k) (j:=M) hc.block.1 hh.1
    (hc.degree.trans (degree_le (Loom.highest _ _))) (hy.trans (degree_le (Loom.highest _ _)))
  have ha := right_ne_zero_of_mul hn
  have hb := left_ne_zero_of_mul hn
  obtain ⟨ht,hb'⟩ := hp
  rw [←Loom.cap_equiv,Loom.weight_mul _ hb ha] at ht hb'
  omega
end Koala73.Rest71.Moss
end
end

/- MossJet71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 54000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Pivot71.Tail.Canvas
open Finset Filtration
attribute [local irreducible] srcCost low volume
theorem volume131327 : volume 42 103 41 101 13742113 131327 = 1271240299875 := by
  rw [shoal_fast (by decide) (by decide)]
  decide +kernel
theorem surplus131327 : Surplus 42 103 41 101 77 131327 13342051 := by
  refine surplus 42 103 41 101 77 131327 13342051 15 2612 2992052 2438 1271240299875
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) ?_ volume131327 (by decide)
  simp only [Tail.shape,card_sigma,four_cost]
  decide +kernel
end Koala73.Pivot71.Tail.Canvas
end
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 39000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Canvas71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third71 Pivot71.Tail.Canvas
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a D W B w b m n : ℕ}
theorem jet131327 (hg : Packet r g t a) (hd : a ≤ 131327)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) : Jet g t 311 :=
  jet (W:=42) (B:=103) (w:=41) (b:=101) (m:=77) hg hd hm (by decide) (by decide) (by decide) (by decide)
    (surplus131327.room (by decide))
theorem bounded131327 (hg : Packet r g t a) (hd : a ≤ 131327)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) : ∃ f, Bounded g t 42 103 311 f :=
  bounded (W:=42) (B:=103) (w:=41) (b:=101) (m:=77) hg hd hm (by decide) (by decide) (by decide) (by decide)
    (surplus131327.room (by decide))
end Koala73.Slices.Orbit.Canvas71
end
end

/- MossBase71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 39000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Moss71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open LakeCount71
open Filtration.Third71
open Power71 (missed Maximal)
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k w q N : ℕ}
variable {f h q₀ : Forms}
variable {l B H b e : ℕ} {U₀ : Finset K}
theorem block (hr : Rest71.Moss.Fits r (pts g t)) (hs : u ⊆ t) (k : ℕ) (hk : k≤139) :
    ∃ h, Slab71.Block k (pts g u) h ∧ Maximal g u k h := by
  obtain ⟨p,hp,hc,hv⟩ := Pivot71.Tail.Tuned.tight_high (k:=139) pins_away hr IRSProfile.card_index (by decide) (by unfold Pivot71.Tail.Tuned.Room; decide)
  apply Slab71.maximal (show k≤155 by omega) hp ⟨hc.1.mono (by decide),hc.2⟩
  rintro _ ⟨z,hz,rfl⟩
  exact thick_anti _ (by omega : k+1 ≤ 140) (hv _ ⟨z,hs hz,rfl⟩)
end Koala73.Slices.Orbit.Moss71
end
end

/- MossCellsA71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Moss
open Finset Filtration Geometry Slab71 MvPolynomial
theorem deepA : rows 0 3 1 0 0 0 177 = 855528200338834 := by decide +kernel
theorem priceA0 : rows 0 3 1 87 0 33 309 = 852761041805409 := by decide +kernel
theorem priceA2 : rows 0 3 1 87 2 28 347 = 856100463299402 := by decide +kernel
theorem priceA3 : rows 0 3 1 87 3 25 377 = 856685980223084 := by decide +kernel
theorem priceA4 : rows 0 3 1 87 4 21 430 = 858525160361941 := by decide +kernel
theorem priceA5 : rows 0 3 1 87 5 16 466 = 856263903441521 := by decide +kernel
theorem priceA6 : rows 0 3 1 87 6 9 424 = 854443544349048 := by decide +kernel
theorem priceA7 : rows 0 3 1 87 7 3 390 = 842023939412269 := by decide +kernel
end Koala73.Rest71.Moss
end
end

/- MossCellsB71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Moss
open Finset Filtration Geometry Slab71 MvPolynomial
theorem deepB : rows 0 4 2 0 0 0 204 = 857213356329468 := by decide +kernel
theorem priceB0 : rows 0 4 2 107 0 29 346 = 854407589569686 := by decide +kernel
theorem priceB1 : rows 0 4 2 107 1 26 372 = 856635079153153 := by decide +kernel
theorem priceB2 : rows 0 4 2 107 2 23 404 = 854615194472403 := by decide +kernel
theorem priceB3 : rows 0 4 2 107 3 18 478 = 858210557556350 := by decide +kernel
theorem priceB4 : rows 0 4 2 107 4 12 466 = 855809555715833 := by decide +kernel
theorem priceB5 : rows 0 4 2 107 5 3 426 = 856591920363457 := by decide +kernel
theorem priceB7 : rows 0 4 2 107 7 3 368 = 800940520782307 := by decide +kernel
end Koala73.Rest71.Moss
end
end

/- MossCellsC71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Moss
open Finset Filtration Geometry Slab71 MvPolynomial
theorem deepC : rows 0 4 6 0 0 0 228 = 858314380681044 := by decide +kernel
theorem priceC0 : rows 0 4 6 132 0 24 360 = 855672456443436 := by decide +kernel
theorem priceC2 : rows 0 4 6 132 2 18 417 = 858348795997626 := by decide +kernel
theorem priceC3 : rows 0 4 6 132 3 14 474 = 858106848895727 := by decide +kernel
theorem priceC4 : rows 0 4 6 132 4 8 478 = 858438007952954 := by decide +kernel
theorem priceC5 : rows 0 4 6 132 5 2 440 = 852448966373895 := by decide +kernel
end Koala73.Rest71.Moss
end
end

/- MossCellsD71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Moss
open Finset Filtration Geometry Slab71 MvPolynomial
theorem deepD : rows 20 3 1 0 0 0 165 = 854999089550058 := by decide +kernel
theorem priceD0 : rows 20 3 1 111 0 55 245 = 856850912750517 := by decide +kernel
theorem priceD4 : rows 20 3 1 111 4 46 271 = 858595939593542 := by decide +kernel
theorem priceD6 : rows 20 3 1 111 6 41 290 = 856698356265569 := by decide +kernel
theorem priceD7 : rows 20 3 1 111 7 38 304 = 855599466377872 := by decide +kernel
theorem priceD8 : rows 20 3 1 111 8 33 333 = 858591618245552 := by decide +kernel
theorem priceD9 : rows 20 3 1 111 9 28 363 = 858181056670686 := by decide +kernel
theorem priceD10 : rows 20 3 1 111 10 22 343 = 857146073528845 := by decide +kernel
theorem priceD11 : rows 20 3 1 111 11 14 327 = 857535987910140 := by decide +kernel
theorem priceD12 : rows 20 3 1 111 12 5 312 = 857249639193692 := by decide +kernel
theorem priceD14 : rows 20 3 1 111 14 5 289 = 829719148014834 := by decide +kernel
end Koala73.Rest71.Moss
end
end

/- MossCellsE71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Moss
open Finset Filtration Geometry Slab71 MvPolynomial
theorem deepE0 : rows 110 0 37 0 0 0 143 = 858115346829818 := by decide +kernel
theorem deepE1 : rows 110 10 5 0 0 0 145 = 858271547496362 := by decide +kernel
theorem deepE2 : rows 110 5 60 0 0 0 150 = 858120401094115 := by decide +kernel
theorem deepE3 : rows 110 17 16 0 0 0 153 = 858403720932830 := by decide +kernel
theorem deepE4 : rows 110 2 1 0 0 0 140 = 855298921861941 := by decide +kernel
theorem deepE5 : rows 110 13 45 0 0 0 155 = 858292381913518 := by decide +kernel
theorem deepE6 : rows 110 21 8 0 0 0 157 = 858297668202106 := by decide +kernel
theorem deepE7 : rows 110 1 55 0 0 0 146 = 858071075318829 := by decide +kernel
theorem deepE8 : rows 110 16 38 0 0 0 157 = 857491317638226 := by decide +kernel
theorem deepE9 : rows 110 7 28 0 0 0 146 = 858512835070761 := by decide +kernel
theorem deepE10 : rows 110 3 77 0 0 0 152 = 856223180092085 := by decide +kernel
theorem deepE11 : rows 110 0 42 0 0 0 143 = 855306337710638 := by decide +kernel
theorem priceE0 : layers U V 3 3300 8082 0 105 76 = 203939848466173 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceE1 : layers U V 3 3300 8082 1 103 78 = 204730332067774 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceE2 : layers U V 3 3300 8082 2 102 79 = 203464675081136 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceE3 : layers U V 3 3300 8082 3 100 80 = 204087749980173 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceE4 : layers U V 3 3300 8082 4 98 82 = 204621177282329 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceE5 : layers U V 3 3300 8082 5 96 84 = 205055147164853 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceE6 : layers U V 3 3300 8082 6 95 85 = 203414151121540 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceE7 : layers U V 3 3300 8082 7 93 86 = 203620365881656 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceE8 : layers U V 3 3300 8082 8 91 88 = 203697313563789 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceE9 : layers U V 3 3300 8082 9 89 90 = 203632433244355 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceE10 : layers U V 3 3300 8082 10 87 92 = 203412421961534 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceE11 : layers U V 3 3300 8082 11 84 96 = 204918324797932 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceE12 : layers U V 3 3300 8082 12 82 98 = 204313593950829 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceE13 : layers U V 3 3300 8082 13 80 101 = 203503152929851 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceE14 : layers U V 3 3300 8082 14 77 104 = 204274662255090 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceE15 : layers U V 3 3300 8082 15 74 109 = 204717792662012 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceE16 : layers U V 3 3300 8082 16 71 113 = 204782484834999 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceE17 : layers U V 3 3300 8082 17 68 118 = 204418651329158 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceE18 : layers U V 3 3300 8082 18 64 126 = 205160531573678 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceE19 : layers U V 3 3300 8082 19 60 134 = 205191237338088 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceE20 : layers U V 3 3300 8082 20 56 144 = 204454732063316 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceE21 : layers U V 3 3300 8082 21 51 157 = 204222701705245 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceE22 : layers U V 3 3300 8082 22 45 150 = 204306743118545 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceE23 : layers U V 3 3300 8082 23 38 143 = 204624860371018 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceE24 : layers U V 3 3300 8082 24 30 137 = 205118857544908 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceE25 : layers U V 3 3300 8082 25 22 132 = 204870079914786 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceE26 : layers U V 3 3300 8082 26 13 126 = 204850507081766 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceE27 : layers U V 3 3300 8082 27 9 122 = 200515268062671 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
end Koala73.Rest71.Moss
end
end

/- MossCellsF71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Moss
open Finset Filtration Geometry Slab71 MvPolynomial
theorem priceF0 : layers U V 3 3300 8082 0 28 288 = 773791115485901 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceF3 : layers U V 3 3300 8082 3 22 367 = 784152188642695 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceF4 : layers U V 3 3300 8082 4 19 425 = 795408666013517 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceF5 : layers U V 3 3300 8082 5 16 505 = 784385818038490 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceF6 : layers U V 3 3300 8082 6 10 550 = 792347678888040 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceF7 : layers U V 3 3300 8082 7 3 471 = 775333936095292 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
end Koala73.Rest71.Moss
end
end

/- MossCellsG71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Moss
open Finset Filtration Geometry Slab71 MvPolynomial
theorem priceG0 : layers U V 3 3300 8082 0 24 336 = 903303893714173 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceG3 : layers U V 3 3300 8082 3 18 449 = 908947988271594 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceG4 : layers U V 3 3300 8082 4 15 538 = 910038942560675 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceG5 : layers U V 3 3300 8082 5 10 660 = 915045010133815 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceG6 : layers U V 3 3300 8082 6 2 550 = 913777026312920 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
end Koala73.Rest71.Moss
end
end

/- MossCellsH71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Moss
open Finset Filtration Geometry Slab71 MvPolynomial
theorem deepH : rows 0 5 2 0 0 0 245 = 857696748368889 := by decide +kernel
theorem priceH0 : rows 0 5 2 129 0 45 286 = 760058979659683 := by decide +kernel
theorem priceH3 : rows 0 5 2 129 3 1 460 = 857616592248259 := by decide +kernel
end Koala73.Rest71.Moss
end
end

/- MossCellsI71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Moss
open Finset Filtration Geometry Slab71 MvPolynomial
theorem priceI0 : layers U V 3 3300 8082 0 45 179 = 480229480221636 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceI5 : layers U V 3 3300 8082 5 36 224 = 475801320375910 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceI7 : layers U V 3 3300 8082 7 31 260 = 472844740913148 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceI8 : layers U V 3 3300 8082 8 27 299 = 477424604978285 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceI9 : layers U V 3 3300 8082 9 22 366 = 479915949147102 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceI10 : layers U V 3 3300 8082 10 16 330 = 477739326790055 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceI11 : layers U V 3 3300 8082 11 8 300 = 477363254911810 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceI12 : layers U V 3 3300 8082 12 4 275 = 455247954034060 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
end Koala73.Rest71.Moss
end
end

/- MossCellsJ71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Moss
open Finset Filtration Geometry Slab71 MvPolynomial
theorem deepJ : rows 0 5 6 0 0 0 296 = 858253293781481 := by decide +kernel
theorem priceJ0 : rows 0 5 6 196 0 45 322 = 808658954611124 := by decide +kernel
theorem priceJ3 : rows 0 5 6 196 3 1 486 = 857989515829764 := by decide +kernel
end Koala73.Rest71.Moss
end
end

/- MossCellsK71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Moss
open Finset Filtration Geometry Slab71 MvPolynomial
theorem deepK : rows 68 3 1 0 0 0 147 = 854099208577582 := by decide +kernel
theorem priceK0 : rows 68 3 1 106 0 72 210 = 857591081305562 := by decide +kernel
theorem priceK7 : rows 68 3 1 106 7 58 235 = 857723273239336 := by decide +kernel
theorem priceK9 : rows 68 3 1 106 9 53 246 = 857009165378359 := by decide +kernel
theorem priceK10 : rows 68 3 1 106 10 50 255 = 856902307050617 := by decide +kernel
theorem priceK11 : rows 68 3 1 106 11 46 267 = 858142058461449 := by decide +kernel
theorem priceK12 : rows 68 3 1 106 12 42 283 = 858020905948701 := by decide +kernel
theorem priceK13 : rows 68 3 1 106 13 37 305 = 858263678392656 := by decide +kernel
theorem priceK14 : rows 68 3 1 106 14 31 293 = 858525586192314 := by decide +kernel
theorem priceK15 : rows 68 3 1 106 15 25 283 = 857364265371862 := by decide +kernel
theorem priceK16 : rows 68 3 1 106 16 17 273 = 857752643822104 := by decide +kernel
theorem priceK18 : rows 68 3 1 106 18 6 257 = 850120667575472 := by decide +kernel
end Koala73.Rest71.Moss
end
end

/- MossCellsL71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Moss
open Finset Filtration Geometry Slab71 MvPolynomial
theorem deepL : rows 0 3 4 0 0 0 188 = 857820493956270 := by decide +kernel
theorem priceL0 : rows 0 3 4 97 0 29 317 = 854962551069723 := by decide +kernel
theorem priceL2 : rows 0 3 4 97 2 25 347 = 851493401907880 := by decide +kernel
theorem priceL3 : rows 0 3 4 97 3 22 376 = 853546246232870 := by decide +kernel
theorem priceL4 : rows 0 3 4 97 4 18 427 = 857235765463961 := by decide +kernel
theorem priceL5 : rows 0 3 4 97 5 13 473 = 857309769670172 := by decide +kernel
theorem priceL6 : rows 0 3 4 97 6 6 431 = 857375893277608 := by decide +kernel
theorem priceL7 : rows 0 3 4 97 7 3 397 = 836657928382083 := by decide +kernel
end Koala73.Rest71.Moss
end
end

/- MossCellsM71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Moss
open Finset Filtration Geometry Slab71 MvPolynomial
theorem deepM : rows 0 5 5 0 0 0 279 = 858088366371853 := by decide +kernel
theorem priceM0 : rows 0 5 5 174 0 45 309 = 795585990085176 := by decide +kernel
theorem priceM3 : rows 0 5 5 174 3 1 477 = 857952115259784 := by decide +kernel
end Koala73.Rest71.Moss
end
end
