-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Estuary040

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/- BightRead71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.BightFlow71
open Geometry Geometry.Bight71 MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol LakeRidge71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k n : ℕ} {z : K}
variable {p : Series}
namespace Equation
variable (h : Equation p)
open Screen LakeScreen71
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
    u.card < 155577000000000000 := by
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
end Koala73.Slices.Orbit.BightFlow71
end
end

/- BightMixed71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.BightFlow71
open Geometry Geometry.Bight71 MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol LakeRidge71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k n : ℕ} {z : K}
variable {f : LakeCove71.Quad}
theorem regular_count (hg : Pond71 r g t a) (hd : a ≤ 131500)
    (hs : u ⊆ t) (ht : f.totalDegree ≤ 8) (hw : WeightCap Fin.val 5 f)
    (ha : pderiv 3 f ≠ 0) :
    (u.filter fun z => eval (jet g z) (pderiv 3 f) = 0).card < 72000000000000 := by
  let v := u.filter fun z => eval (jet g z) (pderiv 3 f) = 0
  have hs' : v ⊆ u := filter_subset _ _
  change v.card < _
  by_contra! hn
  have hp : (pderiv 3 f).totalDegree ≤ 7 := LakeCove71.total ((WeightCap.of_total ht).pd 3)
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
    (hs : u ⊆ t) (hl : 155649000000000000 ≤ u.card)
    (ht : f.totalDegree ≤ 8) (hw : WeightCap Fin.val 5 f)
    (hv : ∀ z ∈ u, eval (jet g z) f = 0) : pderiv 2 (pderiv 3 f) = 0 := by
  by_contra ha
  have hn : pderiv 3 f ≠ 0 := fun he => ha (by rw [he,map_zero])
  have hp : (pderiv 3 f).totalDegree ≤ 7 := LakeCove71.total ((WeightCap.of_total ht).pd 3)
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
end Koala73.Slices.Orbit.BightFlow71
end
end

/- CoveArcFull71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.CoveArc71
open Geometry Geometry.Bight71 MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol LakeRidge71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k n : ℕ} {z : K}
variable {f : LakeCove71.Quad}
theorem eighth (hg : Pond71 r g t a) (hd : a ≤ 131500)
    (hs : u ⊆ t) (hl : 155649000000000000 ≤ u.card)
    (ht : f.totalDegree ≤ 8) (hw : WeightCap Fin.val 5 f)
    (hv : ∀ z ∈ u, eval (jet g z) f = 0) : f = 0 := by
  by_cases hj : (3 : Fin 4) ∈ f.vars
  · have hn : pderiv 3 f ≠ 0 := fun he => LakeCove71.absent (ht.trans_lt (by decide)) he hj
    have hw' : WeightCap Fin.val 2 (pderiv 3 f) := hw.pd _
    have ht' : (pderiv 3 f).totalDegree ≤ 7 := LakeCove71.total ((WeightCap.of_total ht).pd 3)
    have hx := LakeCove71.low_index (ht'.trans_lt (by decide)) hw' (show 2 < (3 : Fin 4).val by decide)
    have ha := BightFlow71.mixed hg hd hs hl ht hw hv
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
    have hh : v.card < 72000000000000 := BightFlow71.regular_count hg hd hs ht hw hn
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
end Koala73.Slices.Orbit.CoveArc71
end
end

/- ChannelWidth71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 39000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.ChannelWidth71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k l B H C D b e n : ℕ}
variable {q f h : Forms}
def frame (n : ℕ) (hn : 27≤n) (hu : n≤1000) : LakeRidge71.Scale 3 :=
  ⟨1,5,n-16,n-13,by decide,by omega,by omega,.inr (by omega),by omega,by omega,by decide⟩
def lower (n : ℕ) (hn : 27≤n) (hu : n≤1000) : LakeRidge71.Scale 2 :=
  ⟨1,5,n,n+3,by decide,by omega,by omega,.inr (by omega),by omega,by omega,by decide⟩
theorem product (hn : 27≤n) (hu : n≤1000) :
    ∏ i, (frame n hn hu).wt i = 1056 := by
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
  rfl
theorem room (hn : 27≤n) (hu : n≤1000)
    (hp : 16*((n+3)*(n+3)*(n+12)) ≤ (n-13)*(n-13)*b*e)
    (hx : 235900*(n-13)*(235900*(n-13))*b*e < u.card * 1056) :
    (lower n hn hu).room u.card := by
  have h := Nat.mul_le_mul_left (235900*235900) hp
  unfold LakeRidge71.Scale.room
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
  simp only [allowance,LakeRidge71.Scale.rate,lower,LakeRidge71.Scale.top, Nat.reduceAdd,ite_true,
    show ¬(1:ℕ)=3 by decide,show ¬(2:ℕ)=3 by decide,ite_false]
  change 1*(235900*(n+3))*(235900*(n+3))*(1+2*5+n+1) < u.card * 66
  nlinarith only [h,hx]
end Koala73.Slices.Orbit.ChannelWidth71
end
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 39000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Canvas71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third71 ChannelWidth71
open Pivot71.Tail.Canvas (combined)
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a D W B w b m n : ℕ}
variable {u U₀ : Finset K} {k l H e : ℕ}
variable {q f h : Forms}
theorem count_wide (hg : Pond71 r g t a) (hd : a ≤ 131500) (hs : u ⊆ t) (ht : u ⊆ U₀)
    (hq : q ≠ 0) (hc : cap H B q) (hv : ∀ z ∈ u, q ∈ thick (strand 3 g z) (k+1))
    (hf : f ≠ 0) (hfc : WeightCap (combined 5) n f) (hfv : ∀ z ∈ u, eval (strand 3 g z) f = 0)
    (hn : 27≤n) (hu : n≤1000)
    (hp : 16*((n+3)*(n+3)*(n+12)) ≤ (n-13)*(n-13)*b*e)
    (hh : B+5*H < e*(k+1)) (he : 0 < e) (hb : e ≤ b)
    (hl : 24582 < b*(l+1)) (ho : Power71.Maximal g U₀ l h)
    (hout : ∀ z ∈ u, eval (strand 3 g z) h ≠ 0) :
    u.card * 1056 ≤ 235900*(n-13)*(235900*(n-13))*b*e := by
  by_contra! hx
  obtain ⟨p,hne,hsub,heq⟩ := descend_jet (Polynomial K) (RatFunc K) f hf
  have hv' : ∀ z ∈ u, eval (LakeRidge71.jet g z) p = 0 := fun z hz => heq _ (hfv z hz)
  have hwt : WeightCap (combined 5) n p := fun i hi => hfc i (hsub hi)
  by_cases hj : (3 : Fin 4) ∈ p.vars
  · let W := frame n hn hu
    have hsize : W.budget*W.budget*b*e < u.card * ∏ i, W.wt i := by
      rw [product]; exact hx
    obtain ⟨c,T,hcard,hT⟩ := full_fibres W.wpos W.wchar (u.image (strand 3 g))
    rw [card_image_of_injOn ((hg.toPacket.strand_inj 3).mono
      (show (u:Set K) ⊆ (t:Set K) from fun _ hx => hs hx))] at hcard
    rw [←hcard] at hsize
    obtain ⟨P,⟨hi⟩⟩ := UpperSelect71.choose hb he
      (by change 0 < 235900*(n-13);omega : 0 < W.budget) T hsize
    by_cases hlarge : 3 ≤ dim P
    · exact LakeAux71.upper (W:=W) (l:=l) (b:=b) (h:=h) hT ht hi hlarge hq hc hv
        (by change 1*B+5*H<_ ;omega) he hb (by change 1*8082+5*3300<_ ;omega) ho hout
    rw [show UpperSelect71.expense b W.budget e (dim P) = W.budget by
      unfold UpperSelect71.expense;split_ifs <;> omega] at hi
    have hproj : ∀ x ∈ T, ∃ z ∈ u, project W.wt c x = LakeRidge71.atJet g z := by
      intro x hx
      obtain ⟨z,hz,he⟩ := mem_image.mp (hT x hx)
      exact ⟨z,hz,he.symm⟩
    let V : LakeRidge71.Cloud W g u := ⟨c,T,P,hi,hproj⟩
    exact LakeRidge71.top_cut71 hg hs hd V (i:=3)
      (hwt.mono (by change n ≤ 16+(n-16); omega))
      (fun j _ => Nat.le_of_lt_succ j.isLt)
      (by change 2*(n-16)+5≤2*(n-13);omega) hv' hj
  have hz : LakeCove71.shrink p = 0 := by
    apply LakeRidge71.sparseOn hg hs hd (room hn hu hp hx)
      (by change 2*n+5 ≤ 2*(n+3);omega)
      ((shrink_weight hwt).mono (by change n ≤ 1+n;omega))
    intro z hz
    exact (LakeCove71.shrink_eval hj g z).trans (hv' z hz)
  apply hne
  rw [← LakeCove71.unshrink hj,hz,map_zero]
end Koala73.Slices.Orbit.Canvas71
end
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 39000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Canvas71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third71 LakeCount71
open Power71 (missed Maximal)
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a D W B w b m n : ℕ}
variable {U₀ : Finset K} {k l H e : ℕ}
variable {q h : Forms}
theorem Jet.final_wide (hj : Jet g t n) (hg : Pond71 r g t a) (hd : a ≤ 131500)
    (hn : 27 ≤ n) (hu : n ≤ 1000) (hs : U₀ ⊆ t) (ho : Maximal g U₀ l h)
    (hq : q ≠ 0) (hc : cap H B q) (hv : ∀ x ∈ pts g U₀, q ∈ thick x (k+1))
    (hp : 16*((n+3)*(n+3)*(n+12)) ≤ (n-13)*(n-13)*b*e)
    (hh : B + 5*H < e*(k+1)) (he : 0 < e) (hb : e ≤ b)
    (hl : 24582 < b*(l+1)) :
    (missed g U₀ h).card * 1056 ≤ 235900*(n-13)*(235900*(n-13))*b*e := by
  obtain ⟨f,hf,hfc,hfv⟩ := hj
  have ht : missed g U₀ h ⊆ U₀ := filter_subset _ _
  exact Canvas71.count_wide (k:=k) hg hd (ht.trans hs) ht hq hc
    (fun z hz => hv _ ⟨z,ht hz,rfl⟩) hf hfc
    (fun z hz => by rw [← aeval_eq_eval]; exact hfv _ ⟨z,hs (ht hz),rfl⟩)
    hn hu hp hh he hb hl ho (fun z hz => (mem_filter.mp hz).2)
end Koala73.Slices.Orbit.Canvas71
end
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Koala73.Slices.Orbit.Canvas71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third71 LakeCount71 Pivot71.Tail.Canvas
open Power71 (missed)
open scoped Polynomial Classical
variable {g : Decoders} {t : Finset K} {n w : ℕ} {h : Forms}
open Power71 (Maximal)
variable {U₀ : Finset K} {k l H e : ℕ}
variable {q : Forms} {a b B : ℕ} {r : I → K}
theorem Jet.trimmed_tight (hj : Jet g U₀ n) (hg : Pond71 r g t a) (hd : a ≤ 131500)
    (hn : 27 ≤ n) (hu : n ≤ 300) (hs : U₀ ⊆ t) (ho : Maximal g U₀ l h)
    (hq : q ≠ 0) (hc : cap H B q) (hv : ∀ x ∈ pts g U₀, q ∈ thick x (k+1))
    (hh : B + 5*H < e*(k+1)) (he : 0 < e) (hb : e ≤ b)
    (hl : 24582 < b*(l+1)) :
    (missed g U₀ h).card * 1056 ≤ 235900*(n+2)*(235900*(n+2))*b*e := by
  obtain ⟨f,hf,hfc,hfv⟩ := hj
  have ht : missed g U₀ h ⊆ U₀ := filter_subset _ _
  exact Canvas71.tight_count (k:=k) hg hd (ht.trans hs) ht hq hc
    (fun z hz => hv _ ⟨z,ht hz,rfl⟩) hf hfc
    (fun z hz => by rw [← aeval_eq_eval]; exact hfv _ ⟨z,ht hz,rfl⟩)
    hn hu hh he hb hl ho (fun z hz => (mem_filter.mp hz).2)
end Koala73.Slices.Orbit.Canvas71
end
end

/- TarnScreen71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.TarnScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {P : Ideal (Forms J)} {v : J → ℕ} {s : ℕ}
theorem pair_bound71 (hg : Packet r g t a) (hd : a ≤ 131500)
    {y : K} (hz : z ∈ t) (hy : y ∈ t) (hne : y ≠ z) :
    (marks r (g z) ∩ marks r (g y)).card ≤ 131500 := by
  have hp : (marks r (g z) ∩ marks r (g y)).card ≤ (g z - g y).natDegree := by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
      (sub_ne_zero.mpr (fun he => hne (hg.inj hy hz he.symm))) P1.node.injective.injOn
    intro i hi
    rw [Polynomial.eval_sub,(mem_filter.mp (mem_inter.mp hi).1).2,
      (mem_filter.mp (mem_inter.mp hi).2).2,sub_self]
  exact hp.trans ((Polynomial.natDegree_sub_le ..).trans
    ((max_le (hg.degree _ hz) (hg.degree _ hy)).trans hd))
theorem except_one71 (hg : Packet r g t a) (hd : a ≤ 131500) :
    ∃ y : K, ∀ z ∈ t, z ≠ y → (marks r (g z)).card ≤ 197000 := by
  by_cases h : ∃ y ∈ t, 197000 < (marks r (g y)).card
  · obtain ⟨y,hy,hμ⟩ := h
    refine ⟨y,fun z hz hne => ?_⟩
    have hp := pair_bound71 hg hd hy hz hne
    have hs := card_le_univ (marks r (g y) ∪ marks r (g z))
    rw [IRSProfile.card_index] at hs
    have ht := card_union_add_card_inter (marks r (g y)) (marks r (g z))
    omega
  push Not at h
  exact ⟨0,fun z hz _ => h z hz⟩
theorem on_marks71 (hg : Packet r g t a) (hd : a ≤ 131500) (hs : u ⊆ t)
    (hc : OnCurve x g u B G 131500) (hz : z ∈ u) (hb : eval (x z) B ≠ 0) (i : I) :
    eval (x z) (tests 131500 shift (baseF ∘ r) B G i) = 0 ↔ i ∈ marks r (g z) := by
  change eval (x z) (readErrors _ r B G i) = 0 ↔ _
  rw [value hc hz ((hg.degree _ (hs hz)).trans hd),mul_eq_zero,
    (map_eq_zero_iff _ baseF.injective),sub_eq_zero,marks,mem_filter]
  simp only [mem_univ,true_and,(pow_ne_zero _ hb),false_or]
end Koala73.Slices.Orbit.TarnScreen71
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.TarnScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {P : Ideal (Forms J)} {v : J → ℕ} {s : ℕ}
theorem no_distribution71 (hg : Packet r g t a) (hd : a ≤ 131500) (hfull : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) (hs : u ⊆ t)
    (hc : OnCurve x g u B G 131500)
    (hμ : 0 < s) (hm : m ≤ 10*s) (hn : n ≤ 2*s)
    (hB : WeightCap v n B) (hG : ∀ l ≤ 131500, WeightCap v (m+l*n) (G l))
    (hp : P.IsPrime) (hon : ∀ q ∈ P, ∀ z ∈ u, eval (x z) q = 0)
    (hb : B ∉ P) (i : J) (hi : v i ≤ m) (hv : ∀ y : K, MvPolynomial.X i - C (x y i) ∉ P)
    (W : Weights u x v P 262144) (hw : 230400*(s : ℚ) ≤ W.total) : False := by
  obtain ⟨y,hy⟩ := except_one71 hg hd
  let c := u.filter fun z => eval (x z) B ≠ 0 ∧ z ≠ y
  have hu : c ⊆ u := filter_subset _ _
  have hf (z : K) (hz : z ∈ c) : eval (x z) B ≠ 0 ∧ z ≠ y := (mem_filter.mp hz).2
  have h : Tarn71.Codes c univ (fun z => marks r (g z)) := by
    refine ⟨by rw [card_univ,IRSProfile.card_index],fun _ _ => subset_univ _,
      fun z hz => hfull _ (hs (hu hz)),fun z hz => hy z (hs (hu hz)) (hf z hz).2,
      fun z hz z' hz' hne => pair_bound71 hg hd (hs (hu hz)) (hs (hu hz')) hne⟩
  have hL (z : K) : WeightCap v m (MvPolynomial.X i - C (x z i)) :=
    ((WeightCap.var (w := v) _).mono hi).sub ((WeightCap.const _).mono (Nat.zero_le _))
  have hh : B * (MvPolynomial.X i - C (x y i)) ∉ P :=
    fun hh => (hv y) ((hp.mem_or_mem hh).resolve_left hb)
  let D := W.trim hu
  have hs' : (1 : ℚ) ≤ s := by exact_mod_cast hμ
  have hm' : (m : ℚ) ≤ 10*s := by exact_mod_cast hm
  have hn' : (n : ℚ) ≤ 2*s := by exact_mod_cast hn
  have ht : 230300*(s : ℚ) ≤ D.total := by
    have hq := W.retain hu (by decide) hh (hB.mul (hL y)) (by
      intro z hz hu'
      rw [map_mul,map_sub,eval_X,eval_C]
      by_cases he : eval (x z) B = 0
      · rw [he,zero_mul]
      have hzy : z = y := by
        by_contra hne
        exact hu' (mem_filter.mpr ⟨hz,he,hne⟩)
      rw [hzy,sub_self,mul_zero])
    change W.total - ((↑(n+m) : ℚ)+1) ≤ D.total at hq
    push_cast at hq
    linarith only [hw,hq,hs',hm',hn']
  have ha (z : K) (hz : z ∈ c) : 1000*D.m z ≤ D.total := by
    have he := D.atom (by decide) (hv z) (hL z) hz (by rw [map_sub,eval_X,eval_C,sub_self])
    linarith only [he,ht,hs',hm']
  exact D.contradiction_tarn71 h hμ hm hn ht ha shift (baseF ∘ r) shift_inj (fun i _ => shift_ne i)
    (fun z hz => (hf z hz).1) (fun q hq z hz => hon _ hq _ (hu hz))
    (fun z hz i _ => on_marks71 hg hd hs hc (hu hz) (hf _ hz).1 i) hB hG
end Koala73.Slices.Orbit.TarnScreen71
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.TarnScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {P : Ideal (Forms J)} {v : J → ℕ} {s : ℕ}
end Koala73.Slices.Orbit.TarnScreen71
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.TarnScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
abbrev Slots71 := Option (Fin (131500+1))
def width71 (m n : ℕ) : Slots71 → ℕ
  | none => n
  | some l => m + l.val*n
def pack71 (B : Forms J) (G : ℕ → Forms J) : Slots71 → Forms J
  | none => B
  | some l => G l.val
def slot71 (l : ℕ) : Slots71 := some ⟨min l 131500,Nat.lt_succ_of_le (min_le_right _ _)⟩
def coords71 (x : K → J → Generic) (B : Forms J) (G : ℕ → Forms J) (z : K) (i : Slots71) :=
  eval (x z) (pack71 B G i)
theorem pack_slot71 (hl : m ≤ 131500) : pack71 B G (slot71 m) = G m := by
  simp only [slot71,pack71,min_eq_left hl]
theorem price_slot71 (m n : ℕ) (l : ℕ) : width71 m n (slot71 l) ≤ m + l*n := by
  simp only [slot71,width71]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (min_le_left _ _)) _
theorem from_coordinates71 (hc : OnCurve x g u B G 131500) :
    OnCurve (coords71 x B G) g u (MvPolynomial.X none)
      (fun l => MvPolynomial.X (slot71 l)) 131500 := by
  intro z hz l hl
  rw [eval_X,eval_X,coords71,coords71,pack_slot71 hl]
  exact hc z hz l hl
theorem moves71 (hc : OnCurve x g u B G 131500) (hz : z ∈ u) :
    coords71 x B G z (slot71 0) = toGeneric (g z) := by
  rw [coords71,pack_slot71 (by decide),hc z hz _ (by decide)]
  simp
end Koala73.Slices.Orbit.TarnScreen71
end
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.TarnScreen71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
open Screen
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d m n : ℕ} {z : K}
variable {J : Type} {x : K → J → Generic}
variable {B : Forms J} {G : ℕ → Forms J}
theorem by_lift71 {σ : Type} [Finite σ] {s : ℕ}
    (hg : Packet r g t a) (hd : a ≤ 131500) (hfull : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) (hs : u ⊆ t)
    (hc : OnCurve x g u B G 131500)
    (hμ : 0 < s) (hm : m ≤ 10*s) (hn : n ≤ 2*s)
    (hv : ∀ y, ∃ z ∈ sees x B u, g z ≠ g y)
    {T : Finset (σ → Generic)} {P : Ideal (Forms σ)} {b : ℚ} {F : Slots71 → Forms σ}
    (h : Concentrated b T P) (hb : 230400*(s : ℚ) ≤ b)
    (hf : ∀ i, (F i).totalDegree ≤ width71 m n i)
    (hj : ∀ x₀ ∈ sites T P, ∃ z ∈ u, ∀ i, eval x₀ (F i) = coords71 x B G z i)
    (hr : ∀ z ∈ u, ∃ x₀ ∈ sites T P, ∀ i, eval x₀ (F i) = coords71 x B G z i) : False := by
  let Q : Ideal (Forms Slots71) := P.comap (aeval (R:=Generic) F).toRingHom
  have hon (q : Forms Slots71) (hq : q ∈ Q) (z : K) (hz : z ∈ u) :
      eval (coords71 x B G z) q = 0 := by
    obtain ⟨x₀,hX,hX'⟩ := hr z hz
    rw [←mapped_eval hX',←aeval_eq_eval]
    exact (mem_filter.mp hX).2 _ hq
  obtain ⟨W,hW⟩ := h.mapped_weights (lt_of_lt_of_le (by positivity) hb) 262144 hf hj
  apply no_distribution71 hg hd hfull hs (from_coordinates71 hc) hμ hm hn
    (WeightCap.var (w := width71 m n) none)
    (fun l _ => (WeightCap.var (w := width71 m n) _).mono (price_slot71 m n l))
    (h.prime.comap _) hon _ (slot71 0) (by exact (price_slot71 m n 0).trans (by simp)) _
    W (hb.trans_eq hW.symm)
  · intro he
    obtain ⟨z,hz,_⟩ := hv 0
    obtain ⟨hz,hnz⟩ := mem_filter.mp hz
    have h0 := hon _ he _ hz
    rw [eval_X] at h0
    exact hnz h0
  · intro y he
    obtain ⟨z,hz,_⟩ := hv y
    have hz' := (mem_filter.mp hz).1
    obtain ⟨z',hz₁,hne⟩ := hv z
    have hz₂ := (mem_filter.mp hz₁).1
    have h0 := hon _ he _ hz'
    have h1 := hon _ he _ hz₂
    rw [map_sub,eval_X,eval_C,moves71 hc hz'] at h0
    rw [map_sub,eval_X,eval_C,moves71 hc hz₂] at h1
    exact hne (injGeneric ((sub_eq_zero.mp h1).trans (sub_eq_zero.mp h0).symm))
end Koala73.Slices.Orbit.TarnScreen71
end
end

/- LinnPack71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Linn71
open MvPolynomial Finset Filter
open scoped Classical
abbrev J := Fin 4
abbrev Vec := J →₀ ℕ
variable {n a b c d : ℕ}
def vec (a b c d : ℕ) : Vec := Finsupp.equivFunOnFinite.symm ![a,b,c,d]
theorem deg (x : Vec) : x.degree = x 0 + x 1 + x 2 + x 3 := by
  rw [Finsupp.degree_eq_sum]
  simp [J,Fin.sum_univ_succ]
  omega
theorem wt (x : Vec) : Finsupp.weight Fin.val x = x 1+2*x 2+3*x 3 := by
  rw [Finsupp.weight_eq_sum]
  simp [J,Fin.sum_univ_succ,smul_eq_mul]
  omega
theorem eta (x : Vec) : vec (x 0) (x 1) (x 2) (x 3) = x := by
  ext i
  fin_cases i <;> rfl
def Box (n : ℕ) (x : Vec) : Prop :=
  x.degree ≤ 16*n ∧ Finsupp.weight Fin.val x ≤ 6*n
abbrev Exps (n : ℕ) := {x : Vec // Box n x}
instance : Fintype (Exps n) := by
  let f : Exps n → ↥(Finsupp.degreeLEFinset J (16*n)) :=
    fun x => ⟨x.val,Finsupp.mem_degreeLEFinset.mpr x.property.1⟩
  exact Fintype.ofInjective f (fun _ _ he => Subtype.ext (congrArg (fun y => (y.1 : Vec)) he))
end Koala73.Geometry.Linn71
end
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Linn71
open MvPolynomial Finset
open scoped Classical
variable {a b c d n : ℕ}
theorem portion (h : b+2*c+3*d ≤ 6*(n+1)) :
    ∃ r s t : ℕ, r ≤ b ∧ s ≤ c ∧ t ≤ d ∧ r+2*s+3*t ≤ 6 ∧
      b-r+2*(c-s)+3*(d-t) ≤ 6*n := by
  by_cases h₀ : b+2*c+3*d ≤ 6
  · exact ⟨b,c,d,by omega⟩
  by_cases h₁ : 2 ≤ d
  · exact ⟨0,0,2,by omega⟩
  by_cases h₂ : 3 ≤ c
  · exact ⟨0,3,0,by omega⟩
  by_cases h₃ : 6 ≤ b
  · exact ⟨6,0,0,by omega⟩
  by_cases h₄ : 1 ≤ d ∧ 3 ≤ b
  · exact ⟨3,0,1,by omega⟩
  by_cases h₅ : 2 ≤ c ∧ 2 ≤ b
  · exact ⟨2,2,0,by omega⟩
  by_cases h₆ : 1 ≤ c ∧ 4 ≤ b
  · exact ⟨4,1,0,by omega⟩
  exact ⟨0,0,1,by omega⟩
theorem split {x : Vec} (h : Box (n+1) x) :
    ∃ u v : Vec, x = u+v ∧ Box n u ∧ Box 1 v := by
  obtain ⟨hu,hv⟩ := h
  rw [deg] at hu
  rw [wt] at hv
  obtain ⟨r,s,t,hr,hs,ht,hi,hj⟩ := portion hv
  let q := min (x 0) (16-r-s-t)
  refine ⟨vec (x 0-q) (x 1-r) (x 2-s) (x 3-t),vec q r s t,?_,?_,?_⟩
  · ext i
    fin_cases i
    · change x 0 = x 0-q+q
      unfold q;omega
    · change x 1 = x 1-r+r
      omega
    · change x 2 = x 2-s+s
      omega
    · change x 3 = x 3-t+t
      omega
  · rw [Box,deg,wt]
    refine ⟨?_,hj⟩
    change x 0-q+(x 1-r)+(x 2-s)+(x 3-t) ≤ 16*n
    unfold q;omega
  · rw [Box,deg,wt]
    refine ⟨?_,hi⟩
    change q+r+s+t ≤ 16
    unfold q;omega
end Koala73.Geometry.Linn71
end
end

/- LinnMap71 -/
section
/- The affine chart proof is adapted from the 73-bit Segre modules. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 21000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Linn71
open MvPolynomial Finset Filter
open scoped Classical
variable {k : Type*} [Field k]
local notation "R" => MvPolynomial J k
variable {m n : ℕ}
abbrev Corners := Exps 1
def tileUnit (j : J) : Corners := ⟨Finsupp.single j 1,by
  rw [Box,Finsupp.degree_single,Finsupp.weight_single,one_smul]
  exact ⟨by decide,by have := j.isLt;change j.val < 4 at this;omega⟩⟩
def tile : MvPolynomial (Corners) k →ₐ[k] R :=
  aeval (fun a => monomial a.val 1)
def tilePoint (x : J → k) : Corners → k :=
  fun i => eval x (monomial i.val 1)
theorem tile_X (i : Corners) :
    tile («X» i : MvPolynomial (Corners) k) = monomial i.val 1 := by simp [tile]
theorem tile_unit (j : J) : tile («X» (tileUnit j) : MvPolynomial (Corners) k) = «X» j := by
  rw [tile_X]; rfl
@[simp] theorem tile_coord (x : J → k) (j : J) : tilePoint x (tileUnit j) = x j :=
  by change eval x («X» j) = _; rw [eval_X]
theorem tilePoint_inj : Function.Injective (tilePoint (k := k)) := by
  intro x y h
  exact funext fun j => by simpa using congrFun h (tileUnit j)
theorem tile_eval (x : J → k) (Q : MvPolynomial (Corners) k) :
    eval (tilePoint x) Q = eval x (tile Q) := by
  have he : (aeval (tilePoint x) : MvPolynomial (Corners) k →ₐ[k] k) = (aeval x).comp (tile (k := k)) := by
    ext i; rw [aeval_X,AlgHom.comp_apply,tile_X,aeval_eq_eval]; rfl
  simpa only [aeval_eq_eval, AlgHom.comp_apply] using DFunLike.congr_fun he Q
theorem tile_surj : Function.Surjective (tile (k := k)) := by
  have he : (tile (k := k)).comp (rename (tileUnit)) = AlgHom.id k R := by
    ext i
    rw [AlgHom.comp_apply,rename_X,tile_unit,AlgHom.id_apply]
  exact fun g => ⟨_,DFunLike.congr_fun he g⟩
theorem tile_monomial {a : J →₀ ℕ} (ha : Box n a) (c : k) :
    ∃ Q : MvPolynomial (Corners) k, Q.totalDegree ≤ n ∧ tile Q = monomial a c := by
  induction n generalizing a with
  | zero =>
    have he : a = 0 := by
      exact (Finsupp.degree_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero ha.1)
    subst a
    exact ⟨C c,by simp, by simp [monomial_zero']⟩
  | succ n ih =>
    obtain ⟨u,v,rfl,hu,hv⟩ := split ha
    obtain ⟨Q,hq,he⟩ := ih hu
    refine ⟨Q * «X» ⟨v,hv⟩, (totalDegree_mul _ _).trans
      (Nat.add_le_add hq (totalDegree_X _).le),?_⟩
    rw [map_mul,tile_X,he,monomial_mul_monomial,mul_one]
theorem tile_lift {p : R} (ht : WeightCap (fun _ => 1) (16*n) p) (hw : WeightCap Fin.val (6*n) p) :
    ∃ Q : MvPolynomial Corners k, Q.totalDegree ≤ n ∧ tile Q = p := by
  choose f hf he using fun a : ↥p.support => tile_monomial (n := n) (a := a.val)
    ⟨by rw [Finsupp.degree_eq_weight_one];exact ht _ a.property, hw _ a.property⟩ (p.coeff a.val)
  refine ⟨∑ a, f a,totalDegree_finsetSum_le (fun i _ => hf i),?_⟩
  rw [map_sum]
  simp_rw [he]
  exact (sum_attach p.support (fun a => monomial a (p.coeff a))).trans (as_sum p).symm
theorem tile_weight {Q : MvPolynomial Corners k} (hq : Q.totalDegree ≤ n) {w : J → ℕ} {c : ℕ}
    (ht : ∀ j : Corners, Finsupp.weight w j.val ≤ c) :
    WeightCap w (c*n) (tile Q) := by
  rw [as_sum Q,map_sum]
  refine WeightCap.sum fun a ha => ?_
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,map_prod,show tile (C (Q.coeff a)) = C (Q.coeff a) from tile.commutes _]
  apply WeightCap.scal
  have hb : Finsupp.degree a ≤ n := (le_totalDegree ha).trans hq
  rw [Finsupp.degree_eq_sum] at hb
  suffices hw : ∀ S : Finset Corners,
      WeightCap w (c*(∑ j ∈ S, a j)) (∏ j ∈ S, tile («X» j ^ a j : MvPolynomial Corners k)) from
    (hw _).mono (Nat.mul_le_mul_left _ hb)
  intro S
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty,sum_empty,mul_zero]; exact WeightCap.one
  | @insert j S hj ih =>
    rw [sum_insert hj,prod_insert hj,map_pow,tile_X,mul_add]
    have hw : WeightCap w c (monomial j.val (1:k)) := by
      intro e he
      rw [mem_singleton.mp (support_monomial_subset he)]
      exact ht j
    exact ((hw.pow _).mono (by simp [mul_comm])).mul ih
end Koala73.Geometry.Linn71
end
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 21000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Linn71
open MvPolynomial Finset Filter
open scoped Classical
variable {k : Type*} [Field k]
local notation "R" => MvPolynomial J k
variable {m n : ℕ}
def torus (k : Type*) [Field k] := RingHom.ker (tile (k := k))
theorem torus_dim : dim (torus k) = Nat.card J := by
  let g : MvPolynomial (Corners) k ⧸ torus k →ₐ[k] R ⧸ (⊥ : Ideal R) :=
    Ideal.quotientMapₐ ⊥ (tile) (by
      intro p hp; exact RingHom.mem_ker.mp hp)
  have he (p) : g (Ideal.Quotient.mk (torus k) p) = Ideal.Quotient.mk ⊥ (tile p) := rfl
  rw [← natDegree_affineHilbertPolynomial_bot (k := k)]
  apply (natDegree_affineHilbertPolynomial_eq_of_finite_of_injective g _ _).symm
  · apply RingHom.Finite.of_surjective
    intro a
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y,rfl⟩ := tile_surj x
    exact ⟨_, he y⟩
  · intro x y h
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [he,he,Ideal.Quotient.eq] at h
    rw [Ideal.Quotient.eq,torus,RingHom.mem_ker,map_sub]
    exact h
theorem torus_thick (x : J → k) (N : ℕ) :
    thick (tilePoint x) N ≤ (thick x N).comap (tile) := by
  have hm : (thick (tilePoint x) 1).map (tile) ≤ thick x 1 := by
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    change tile p ∈ thick x 1
    rw [thick_one,aeval_eq_eval,←tile_eval,←aeval_eq_eval]
    exact thick_one.mp hp
  rw [← Ideal.map_le_iff_le_comap,thick_eq_pow,thick_eq_pow x,Ideal.map_pow]
  exact Ideal.pow_right_mono hm _
end Koala73.Geometry.Linn71
end
end

/- LinnShell71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
noncomputable section
namespace Koala73.Geometry.Linn71
open MvPolynomial Finset
open scoped Classical
variable {n a b c d : ℕ}
def Inner (n : ℕ) (x : Vec) : Prop :=
  x.degree + 10800 ≤ 16*n ∧ Finsupp.weight Fin.val x + 6000 ≤ 6*n
abbrev Core (n : ℕ) := {x : Vec // Inner n x}
abbrev Shell (n : ℕ) := {x : Exps n // ¬ Inner n x.val}
def outer (x : Core n) : Exps n :=
  ⟨x.val,by have := x.property;unfold Inner at this;unfold Box;omega⟩
instance : Fintype (Core n) :=
  Fintype.ofInjective outer (fun _ _ he => Subtype.ext (congrArg (fun y => (y.1 : Vec)) he))
abbrev Site (n : ℕ) := ↥(Finsupp.degreeLEFinset (Fin 3) n)
def site (a b c : ℕ) (h : a+b+c ≤ n) : Site n :=
  ⟨Finsupp.equivFunOnFinite.symm ![a,b,c],Finsupp.mem_degreeLEFinset.mpr (by
    rw [Finsupp.degree_eq_sum]
    simpa [Fin.sum_univ_succ,add_assoc] using h)⟩
def back (n : ℕ) (l : Fin 37) (x : Site n) : ℕ × ℕ × ℕ :=
  let i := x.val 0
  let j := x.val 1
  let k := x.val 2
  if l.val < 10 then (10*k+l.val,i,j)
  else if l.val < 23 then (10*(n-i-j-k)+13*k+(l.val-10),i+k,j)
  else (10*(n-i-j-k)+13*i+14*k+(l.val-23),i,j+k)
theorem triples (h : b+c ≤ n) (h₁ : a < 10*(n-b-c)+13*b+14*c) :
    ∃ l : Fin 37, ∃ x : Site n, back n l x = (a,b,c) := by
  by_cases he : a < 10*(n-b-c)
  · refine ⟨⟨a%10,by omega⟩,site b c (a/10) (by omega),?_⟩
    rw [back,ite_eq_left (by dsimp;omega)]
    change (10*(a/10)+a%10,b,c) = _
    rw [show 10*(a/10)+a%10=a by omega]
  let r := a-10*(n-b-c)
  by_cases hx : r < 13*b
  · refine ⟨⟨10+r%13,by omega⟩,site (b-r/13) c (r/13) (by omega),?_⟩
    rw [back,ite_eq_right (by dsimp;omega),ite_eq_left (by dsimp;omega)]
    change (10*(n-(b-r/13)-c-r/13)+13*(r/13)+(10+r%13-10),b-r/13+r/13,c) = _
    simp only [Prod.mk.injEq]; refine ⟨?_,?_,?_⟩
    all_goals first | trivial | omega
  let v := r-13*b
  refine ⟨⟨23+v%14,by omega⟩,site b (c-v/14) (v/14) (by omega),?_⟩
  rw [back,ite_eq_right (by dsimp;omega),ite_eq_right (by dsimp;omega)]
  change (10*(n-b-(c-v/14)-v/14)+13*b+14*(v/14)+(23+v%14-23),b,c-v/14+v/14) = _
  simp only [Prod.mk.injEq]; refine ⟨?_,?_,?_⟩
  all_goals first | trivial | omega
abbrev Code (n : ℕ) :=
  (Fin 10800 × Fin 6 × Fin 3 × Fin 2 × Site (n+6000)) ⊕
  (Fin 6000 × Fin 3 × Fin 2 × Fin 37 × Site (n+6000))
def decode (n : ℕ) : Code n → Vec
  | .inl (e,r,s,t,x) =>
    let b := 6*x.val 0+r.val
    let c := 3*x.val 1+s.val
    let d := 2*x.val 2+t.val
    vec (16*n-e.val-b-c-d) b c d
  | .inr (e,s,t,l,x) =>
    let y := back (n+6000) l x
    let c := 3*y.2.1+s.val
    let d := 2*y.2.2+t.val
    vec y.1 (6*n-e.val-2*c-3*d) c d
theorem covers {x : Vec} (h : Box n x) (he : ¬ Inner n x) :
    ∃ i : Code n, decode n i = x := by
  rw [Box,deg,wt] at h
  rw [Inner,deg,wt] at he
  by_cases hh : 16*n < x 0+x 1+x 2+x 3+10800
  · refine ⟨.inl (⟨16*n-(x 0+x 1+x 2+x 3),by omega⟩,⟨x 1%6,by omega⟩,
      ⟨x 2%3,by omega⟩,⟨x 3%2,by omega⟩,site (x 1/6) (x 2/3) (x 3/2) (by omega)),?_⟩
    change vec (16*n-(16*n-(x 0+x 1+x 2+x 3))-(6*(x 1/6)+x 1%6)-
        (3*(x 2/3)+x 2%3)-(2*(x 3/2)+x 3%2))
        (6*(x 1/6)+x 1%6) (3*(x 2/3)+x 2%3) (2*(x 3/2)+x 3%2) = x
    refine Eq.trans ?_ (eta x)
    congr 1 <;> omega
  obtain ⟨l,v,hv⟩ := triples (a:=x 0) (b:=x 2/3) (c:=x 3/2) (n:=n+6000)
    (by omega) (by omega)
  refine ⟨.inr (⟨6*n-(x 1+2*x 2+3*x 3),by omega⟩,⟨x 2%3,by omega⟩,
    ⟨x 3%2,by omega⟩,l,v),?_⟩
  simp only [decode,hv]
  refine Eq.trans ?_ (eta x)
  congr 1 <;> omega
theorem shell_card (n : ℕ) : Fintype.card (Shell n) ≤ 1720800*(n+6000+3).choose 3 := by
  choose f hf using fun x : Shell n => covers x.val.property x.property
  have hi : Function.Injective f := by
    intro x y h
    exact Subtype.ext (Subtype.ext ((hf x).symm.trans ((congrArg (decode n) h).trans (hf y))))
  refine (Fintype.card_le_of_injective f hi).trans ?_
  simp [Code,Site,Finsupp.card_degreeLEFinset]
  <;> omega
theorem gap (n : ℕ) : Fintype.card (Exps n) - Fintype.card (Core n) ≤
    1720800*(n+6000+3).choose 3 := by
  let e : Core n ≃ {x : Exps n // Inner n x.val} :=
    ⟨fun x => ⟨outer x,x.property⟩,fun x => ⟨x.val.val,x.property⟩,
      fun x => rfl,fun x => rfl⟩
  rw [Fintype.card_congr e,←Fintype.card_subtype_compl]
  exact shell_card n
end Koala73.Geometry.Linn71
end
end

/- LinnHilbert71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Linn71
open MvPolynomial Finset Filter Module
open scoped Classical
variable {k : Type*} [Field k]
local notation "R" => MvPolynomial J k
variable {f : MvPolynomial J k} {n : ℕ}
def surface (f : R) := Ideal.comap tile (Ideal.span {f})
theorem surface_dim (hn : f ≠ 0) : dim (surface f) ≤ 3 := by
  obtain ⟨Q,rfl⟩ := tile_surj f
  have hP : (torus k).IsPrime := RingHom.ker_isPrime _
  have hne : Q ∉ torus k := fun hz => hn (RingHom.mem_ker.mp hz)
  have hu := (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
    hP (f := Q) hne le_rfl).1
  have h₁ : torus k ≤ surface (tile Q) := by
    intro x hx
    change tile x ∈ Ideal.span {tile Q}
    rw [RingHom.mem_ker.mp hx]
    exact Ideal.zero_mem _
  have h₂ : Q ∈ surface (tile Q) := Ideal.subset_span (Set.mem_singleton _)
  have hr : dim (surface (tile Q)) ≤ dim (torus k ⊔ Ideal.span {Q}) :=
    natDegree_affineHilbertPolynomial_le_of_le
      (sup_le h₁ ((Ideal.span_singleton_le_iff_mem _).mpr h₂))
  exact (hr.trans hu).trans_eq (by change dim (torus k) - 1 = 3;rw [torus_dim];simp [J])
abbrev big (k : Type*) [Field k] (n : ℕ) := restrictSupport k {a : Vec | Box n a}
abbrev small (k : Type*) [Field k] (n : ℕ) := restrictSupport k {a : Vec | Inner n a}
theorem big_mem {p : R} (hp : p ∈ small k n)
    (ht : WeightCap (fun _ => 1) 10800 f) (hw : WeightCap Fin.val 6000 f)
    (hn : 1000 ≤ n) : p*f ∈ big k n := by
  have h : ∀ a ∈ p.support, Inner n a := fun _ ha => (mem_restrictSupport_iff k).mp hp ha
  have h₁ : WeightCap (fun _ => 1) (16*n-10800) p := by
    intro a ha
    rw [←Finsupp.degree_eq_weight_one]
    exact Nat.le_sub_of_add_le (h a ha).1
  have h₂ : WeightCap Fin.val (6*n-6000) p := fun a ha => Nat.le_sub_of_add_le (h a ha).2
  apply (mem_restrictSupport_iff k).mpr
  intro a ha
  refine ⟨?_,?_⟩
  · rw [Finsupp.degree_eq_weight_one]
    exact (h₁.mul ht a ha).trans (by omega)
  · exact (h₂.mul hw a ha).trans (by omega)
def project (f : R) (n : ℕ) : big k n →ₗ[k] R ⧸ Ideal.span {f} :=
  (Ideal.Quotient.mkₐ k (Ideal.span {f})).toLinearMap.comp (big k n).subtype
theorem ker_bound (hf : f ≠ 0) (ht : WeightCap (fun _ => 1) 10800 f)
    (hw : WeightCap Fin.val 6000 f) (hn : 1000 ≤ n) :
    Fintype.card (Core n) ≤ finrank k (LinearMap.ker (project f n)) := by
  let _ : Fintype {a : Vec | Box n a} := inferInstanceAs (Fintype (Exps n))
  let _ : Fintype {a : Vec | Inner n a} := inferInstanceAs (Fintype (Core n))
  let _ : Module.Finite k (big k n) := Module.Finite.of_basis (basisRestrictSupport k _)
  let g : small k n →ₗ[k] big k n :=
    ((LinearMap.mulRight k f).comp (small k n).subtype).codRestrict _ fun p =>
      big_mem p.property ht hw hn
  let j := g.codRestrict (LinearMap.ker (project f n)) fun p => by
    rw [LinearMap.mem_ker]
    change Ideal.Quotient.mk (Ideal.span {f}) (p.val * f) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  have hi : Function.Injective j := fun _ _ h =>
    Subtype.ext (mul_right_cancel₀ hf (congrArg (fun v => v.val.val) h))
  have he : finrank k (small k n) = Fintype.card (Core n) :=
    Module.finrank_eq_card_basis (basisRestrictSupport k {a : Vec | Inner n a})
  exact he.symm.trans_le (LinearMap.finrank_le_finrank_of_injective hi)
theorem image_bound (f : R) (n : ℕ) :
    affineHilbertFunction (surface f) n ≤ finrank k (LinearMap.range (project f n)) := by
  let _ : Fintype {a : Vec | Box n a} := inferInstanceAs (Fintype (Exps n))
  let _ : Module.Finite k (big k n) := Module.Finite.of_basis (basisRestrictSupport k _)
  let V := quotientDegreeLE (surface f) n
  let g : MvPolynomial Corners k ⧸ surface f →ₐ[k] R ⧸ Ideal.span {f} :=
    Ideal.quotientMapₐ _ tile le_rfl
  have he (p) : g (Ideal.Quotient.mk (surface f) p) = Ideal.Quotient.mk _ (tile p) := rfl
  have hi : Function.Injective g := by
    intro x y h
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [he,he,Ideal.Quotient.eq] at h
    rw [Ideal.Quotient.eq,surface,Ideal.mem_comap,map_sub]
    exact h
  let j := (g.toLinearMap.comp V.subtype).codRestrict (LinearMap.range (project f n)) fun x => by
    obtain ⟨p,hp,hp'⟩ := mem_quotientDegreeLE.mp x.property
    have hb : tile p ∈ big k n := by
      apply (mem_restrictSupport_iff k).mpr
      intro a ha
      refine ⟨?_,?_⟩
      · rw [Finsupp.degree_eq_weight_one]
        exact tile_weight hp (w:=fun _ => 1) (fun j => by rw [←Finsupp.degree_eq_weight_one];exact j.property.1) a ha
      · exact tile_weight hp (w:=Fin.val) (fun j => j.property.2) a ha
    refine ⟨⟨tile p,hb⟩,?_⟩
    change Ideal.Quotient.mk _ (tile p) = g x.val
    rw [←hp',he]
  have hj : Function.Injective j := fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h))
  exact LinearMap.finrank_le_finrank_of_injective hj
theorem surface_hf (hf : f ≠ 0) (ht : WeightCap (fun _ => 1) 10800 f)
    (hw : WeightCap Fin.val 6000 f) (hn : 1000 ≤ n) :
    affineHilbertFunction (surface f) n ≤ 1720800*(n+6000+3).choose 3 := by
  let _ : Fintype {a : Vec | Box n a} := inferInstanceAs (Fintype (Exps n))
  let _ : Module.Finite k (big k n) := Module.Finite.of_basis (basisRestrictSupport k _)
  have he : finrank k (big k n) = Fintype.card (Exps n) :=
    Module.finrank_eq_card_basis (basisRestrictSupport k {a : Vec | Box n a})
  have := (project f n).finrank_range_add_finrank_ker
  have := ker_bound hf ht hw hn
  have := image_bound f n
  have := gap n
  omega
end Koala73.Geometry.Linn71
end
end

/- LinnLocal71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Linn71
open MvPolynomial Finset Filter Module
open scoped Classical
variable {k : Type*} [Field k]
local notation "R" => MvPolynomial J k
variable {f : MvPolynomial J k} {n : ℕ}
local notation "R₃" => MvPolynomial (Fin 3) k
theorem bottom (x : J → k) (n : ℕ) :
    localSize ⊥ x n = (n+4).choose 4 := by
  rw [localSize,bot_sup_eq,← (thick_equiv x n).some.finrank_eq]
  change affineHilbertFunction (⊥ : Ideal R) n = _
  rw [affineHilbertFunction_bot]
  simp [J]
theorem cut_local (x : J → k) (hx : eval x f = 0) (n : ℕ) :
    affineHilbertFunction (⊥ : Ideal R₃) (n+1) ≤ localSize (Ideal.span {f}) x (n+1) := by
  have hg : f ∈ thick x 1 := by rwa [thick_one,aeval_eq_eval]
  have h := local_step ⊥ ⊥ f x n 1 bot_le hg
  rw [bot_sup_eq,bottom,bottom,show n+1+4=n+4+1 by omega,Nat.choose_succ_succ' (n+4) 3] at h
  rw [affineHilbertFunction_bot]
  simpa using Nat.le_of_add_le_add_right h
theorem surface_local (x : J → k) (hx : eval x f = 0) (n : ℕ) :
    affineHilbertFunction (⊥ : Ideal R₃) (n+1) ≤ localSize (surface f) (tilePoint x) (n+1) := by
  let A := surface f ⊔ thick (tilePoint x) (n+1+1)
  let «Y» := Ideal.span {f} ⊔ thick x (n+1+1)
  let g : MvPolynomial Corners k ⧸ A →ₐ[k] R ⧸ «Y» :=
    Ideal.quotientMapₐ _ tile (sup_le
      (Ideal.comap_mono (show Ideal.span {f} ≤ «Y» from le_sup_left))
      ((torus_thick x _).trans (Ideal.comap_mono le_sup_right)))
  have hg : Function.Surjective g := by
    intro a
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q,rfl⟩ := tile_surj p
    exact ⟨Ideal.Quotient.mk A q,rfl⟩
  exact (cut_local x hx n).trans (LinearMap.finrank_le_finrank_of_surjective (f := g.toLinearMap) hg)
theorem surface_volume {T : Finset (J → k)} (hx : ∀ x ∈ T, eval x f = 0)
    (hn : 0 < n) : T.card * affineHilbertFunction (⊥ : Ideal R₃) n ≤
      volume (surface f) (T.image tilePoint) n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [volume,sum_image tilePoint_inj.injOn]
  simpa using sum_le_sum (s := T) fun x hx' => surface_local x (hx x hx') m
end Koala73.Geometry.Linn71
end
end

/- LinnMass71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Linn71
open MvPolynomial Finset Filter Module
open scoped Classical
variable {k : Type*} [Field k]
local notation "R" => MvPolynomial J k
variable {f : MvPolynomial J k} {n : ℕ}
local notation "R₃" => MvPolynomial (Fin 3) k
variable {p : ℕ → ℚ}
theorem surface_leading (hf : f ≠ 0) (ht : WeightCap (fun _ => 1) 10800 f)
    (hw : WeightCap Fin.val 6000 f) :
    (affineHilbertPolynomial (surface f)).coeff 3 ≤
      1720800 * (affineHilbertPolynomial (⊥ : Ideal R₃)).leadingCoeff := by
  let A := surface f
  let H := affineHilbertPolynomial (⊥ : Ideal R₃)
  let D := Polynomial.X + Polynomial.C (6000 : ℚ)
  let P := Polynomial.C (1720800 : ℚ) * H.comp D
  have dh : H.natDegree = 3 := by
    rw [show H = _ from rfl,natDegree_affineHilbertPolynomial_bot]
    simp
  have dd : D.natDegree = 1 := Polynomial.natDegree_X_add_C _
  have dg : (H.comp D).natDegree = 3 := by rw [Polynomial.natDegree_comp,dh,dd,mul_one]
  have hf' : P.natDegree ≤ 3 := (Polynomial.natDegree_C_mul_le _ _).trans_eq dg
  by_contra! hh
  have heq : (H.comp D).coeff 3 = H.leadingCoeff := by
    rw [←dg,Polynomial.coeff_natDegree,Polynomial.leadingCoeff_comp (by omega)]
    simp [D]
  have hl : P.coeff 3 < (affineHilbertPolynomial A).coeff 3 := by
    rw [Polynomial.coeff_C_mul,heq]
    exact hh
  obtain ⟨b,hb⟩ := eventually_atTop.1 (eventually_eval_affineHilbertPolynomial (⊥ : Ideal R₃))
  obtain ⟨n,hn,hg,hb',ht'⟩ := ((cap_lower hf' (surface_dim hf) hl).and
    ((eventually_eval_affineHilbertPolynomial A).and
      ((eventually_ge_atTop b).and (eventually_ge_atTop 1000)))).exists
  have hu := hb (n+6000) (by omega)
  have hcast : (↑(n+6000 : ℕ) : ℚ) = (n:ℚ)+6000 := by push_cast; rfl
  rw [hcast] at hu
  rw [hg,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,
    show D = _ from rfl,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,
    show H = _ from rfl,hu] at hn
  have hc : affineHilbertFunction A n ≤ 1720800 * affineHilbertFunction (⊥ : Ideal R₃) (n+6000) := by
    rw [affineHilbertFunction_bot]
    simpa using surface_hf hf ht hw ht'
  exact hn.not_ge (by exact_mod_cast hc)
theorem surface_large {T : Finset (J → k)} (hf : f ≠ 0)
    (ha : WeightCap (fun _ => 1) 10800 f) (hw : WeightCap Fin.val 6000 f)
    (hx : ∀ x ∈ T, eval x f = 0) (hp : ∀ n, 0 < p n) (ht : p 3 * 1720800 < (T.card : ℚ)) :
    ¬ Low p (T.image tilePoint) (surface f) := by
  intro h
  obtain ⟨Q,hq,hc,he⟩ := h.at_degree (surface_dim hf)
  let H := affineHilbertPolynomial (⊥ : Ideal R₃)
  let M := Polynomial.C (T.card : ℚ) * H
  have hd : H.natDegree = 3 := by
    rw [show H = _ from rfl,natDegree_affineHilbertPolynomial_bot]
    simp
  have hm : M.natDegree ≤ 3 := (Polynomial.natDegree_C_mul_le _ _).trans_eq hd
  have hh : Q.coeff 3 < M.coeff 3 := by
    refine hc.trans_lt ?_
    rw [Polynomial.coeff_C_mul,←hd,Polynomial.coeff_natDegree,hd]
    refine (mul_le_mul_of_nonneg_left (surface_leading hf ha hw) (hp _).le).trans_lt ?_
    rw [←mul_assoc]
    exact mul_lt_mul_of_pos_right ht (leadingCoeff_affineHilbertPolynomial_pos bot_ne_top)
  obtain ⟨n,h₁,h₂,h₃,h₄⟩ := (he.and ((cap_lower hq hm hh).and
    ((eventually_eval_affineHilbertPolynomial (⊥ : Ideal R₃)).and (eventually_gt_atTop 0)))).exists
  apply (not_lt_of_ge h₁)
  rw [Polynomial.eval_mul,Polynomial.eval_C,show H = _ from rfl,h₃] at h₂
  exact h₂.trans_le (by exact_mod_cast surface_volume hx h₄)
theorem surface_choose {T : Finset (J → k)} (hf : f ≠ 0)
    (ha : WeightCap (fun _ => 1) 10800 f) (hw : WeightCap Fin.val 6000 f)
    (hx : ∀ x ∈ T, eval x f = 0) (hz : p 0 = 1) (hp : ∀ n, 0 < p n)
    (ht : p 3 * 1720800 < (T.card : ℚ)) :
    ∃ P, Selected p (T.image tilePoint) P ∧ dim P ≤ 3 := by
  obtain ⟨P,hP,hd⟩ := select_under hz hp (surface_large hf ha hw hx hp ht)
  exact ⟨P,hP,hd.trans (surface_dim hf)⟩
end Koala73.Geometry.Linn71
end
end

/- LinnPrime71 -/
section
/- The affine chart proof is adapted from the 73-bit Segre modules. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 21000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Linn71
open MvPolynomial Finset Filter
open scoped Classical
variable {k : Type*} [Field k]
local notation "R" => MvPolynomial J k
variable {m n : ℕ}
abbrev pushTile : R →ₐ[k] MvPolynomial (Corners) k := rename (tileUnit)
variable {T : Finset (J → k)} {P : Ideal (MvPolynomial (Corners) k)}
  {B : ℚ}
theorem tile_back (x : J → k) (p : R) :
    eval (tilePoint x) (pushTile p) = eval x p := by
  rw [pushTile, eval_rename]
  have he : tilePoint x ∘ tileUnit = x := by ext i; simp
  rw [he]
theorem tile_axis (h : Concentrated B (T.image (tilePoint)) P)
    (hc : 1 < B) (hd : ((16:ℕ) : ℚ) < B) (i : Corners) :
    MvPolynomial.X i - pushTile (monomial i.val (1:k)) ∈ P := by
  refine h.impose (by linarith) (t := 1) (by decide) ?_ ?_
  · intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp (mem_filter.mp hx).1
    rw [thick_one,aeval_eq_eval,map_sub,eval_X,tile_back]
    exact sub_self _
  · have he : (pushTile (monomial i.val (1:k))).totalDegree ≤ (16:ℕ) :=
      (totalDegree_rename_le _ _).trans ((totalDegree_monomial_le _ _).trans
        (show i.val.degree ≤ 16 from i.property.1))
    rw [Nat.cast_one,mul_one]
    refine lt_of_le_of_lt (Nat.cast_le.mpr (totalDegree_sub _ _)) ?_
    rw [totalDegree_X,Nat.cast_max,Nat.cast_one]
    exact max_lt hc (lt_of_le_of_lt (Nat.cast_le.mpr he) hd)
theorem tile_mod (h : Concentrated B (T.image (tilePoint)) P)
    (hc : 1 < B) (hd : ((16:ℕ) : ℚ) < B) (Q : MvPolynomial (Corners) k) :
    Q - pushTile (tile Q) ∈ P := by
  let π := Ideal.Quotient.mkₐ k P
  have he : π = π.comp ((pushTile).comp (tile)) := by
    ext i
    rw [AlgHom.comp_apply,AlgHom.comp_apply,tile_X]
    exact Ideal.Quotient.eq.mpr (tile_axis h hc hd i)
  exact Ideal.Quotient.eq.mp (DFunLike.congr_fun he Q)
end Koala73.Geometry.Linn71
end
end

/- BeckSample71 -/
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
abbrev At := J → Generic
abbrev Forms := MvPolynomial J Generic
abbrev ProductRing := MvPolynomial Corners Generic
def wt (j : J) : ℕ := if j=3 then 2000 else 1200
def rate (_ : ℕ) := 230400 * 300
def whereJet (g : Decoders) (z : K) (i : J) : Generic :=
  if i = 3 then 0 else atJet (k:=3) g z i
theorem pos (i : J) : 0 < wt i := by fin_cases i <;> decide
theorem wchar (i : J) : (wt i : Generic) ≠ 0 :=
  fun hz => Nat.not_dvd_of_pos_of_lt (pos i) (by fin_cases i <;> decide : wt i < 2130706433)
    ((CharP.cast_eq_zero_iff _ 2130706433 _).mp hz)
theorem inj (h : Packet r g t a) : Set.InjOn (whereJet g) (t : Set K) := by
  intro x hx y hy he
  have hv : toGeneric (jet g x (0 : J)) = toGeneric (jet g y (0 : J)) := congrFun he 0
  rw [jet0,jet0] at hv
  exact h.inj hx hy (injGeneric hv)
structure Grid (g : Decoders) (t : Finset K) where
  c : At
  T : Finset At
  P : Ideal ProductRing
  dense : Concentrated (rate (dim P)) (T.image tilePoint) P
  projected : ∀ x ∈ T, ∃ z ∈ t, Geometry.project wt c x = whereJet g z
theorem grid (hg : Pond71 r g t a) (hs : u ⊆ t)
    (hl : 164450000000000000 ≤ u.card) :
    Nonempty (Grid g u) := by
  obtain ⟨c,T,hT,hproj⟩ := full_fibres pos wchar (u.image (whereJet g))
  rw [card_image_of_injOn ((inj hg.toPacket).mono
    (show (u:Set K) ⊆ (t:Set K) from fun _ hx => hs hx))] at hT
  let p : ℕ → ℚ := fun i => allowance rate i
  have hr (i : ℕ) : 0 < rate i := by unfold rate;decide
  have hp (i : ℕ) : 0 < p i := by unfold p;exact_mod_cast allowance_pos rate hr i
  have hc : allowance rate 3 * 1720800 < T.card := by
    rw [hT]
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right (∏ i, wt i) hl)
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
    decide +kernel
  let F := pull wt c (MvPolynomial.X 3 : Forms)
  have hF : F ≠ 0 :=
    (map_ne_zero_iff _ (pull_injective _ pos _)).mpr (X_ne_zero _)
  have h₁ : WeightCap (fun _ => 1) 10800 F :=
    WeightCap.power (a:=fun _ => 1) (t:=wt)
      ((WeightCap.var (w:=fun i => wt i * 1) 3).mono (by decide)) c
  have h₂ : WeightCap Fin.val 6000 F :=
    WeightCap.power (a:=Fin.val) (t:=wt)
      ((WeightCap.var (w:=fun i => wt i * i.val) 3).mono (by decide)) c
  have hf : ∀ x ∈ T, eval x F = 0 := by
    intro x hx
    obtain ⟨z,hz,hx'⟩ := mem_image.mp (hproj x hx)
    rw [show F = _ from rfl,eval_pull,←hx']
    rw [eval_X]; rfl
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
end Koala73.Slices.Orbit.Beck71
end
end

/- BeckGrid71 -/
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
theorem large : ((16:ℕ) : ℚ) < (rate (dim V.P) : ℚ) := by unfold rate;norm_num
include V in
theorem one_lt : 1 < (rate (dim V.P) : ℚ) := by unfold rate;norm_num
include V in
theorem pay_pos : 0 < (rate (dim V.P) : ℚ) := by unfold rate;norm_num
def floor : Ideal (Forms) := V.P.comap (pushTile)
def locus : Ideal (Forms) := downstairs wt V.c V.floor
variable {p : Forms}
theorem identity (ht : WeightCap (fun i => wt i * 1) 16000 p)
    (hi : WeightCap (fun i => wt i * i.val) 6000 p)  (hv : ∀ z ∈ V.labels, eval (whereJet g z) p = 0) : p ∈ V.locus := by
  obtain ⟨Q,hQ,hq⟩ := tile_lift (n:=1000)
    (WeightCap.power (a:=fun _ => 1) (t:=wt) ht V.c)
    (WeightCap.power (a:=Fin.val) (t:=wt) hi V.c)
  have hm : Q ∈ V.P := by
    refine V.dense.impose V.pay_pos (by decide : 0 < 1) ?_ ?_
    · intro y hy
      obtain ⟨z,hz,x,rfl,hx⟩ := V.labelled y hy
      rw [thick_one,aeval_eq_eval,tile_eval,hq,eval_pull,hx,hv z hz]
    · rw [Nat.cast_one,mul_one]; exact_mod_cast hQ.trans_lt (show 1000 < rate (dim V.P) by unfold rate;decide)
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
  · exact ((WeightCap.var i).mono (by fin_cases i <;> decide)).sub ((WeightCap.const _).mono (by decide))
  · exact ((WeightCap.var i).mono (by fin_cases i <;> decide)).sub
      ((WeightCap.const _).mono (by decide))
  intro z hz
  have he : whereJet g z = whereJet g y := by
    funext l; simp [whereJet,atJet,jet,hn z hz]
  rw [map_sub,eval_X,eval_C,he,sub_self]
end Grid
end Koala73.Slices.Orbit.Beck71
end
end

/- BeckMotion71 -/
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
open Motion
def axis : Bool → Sail.J → ℕ
  | false => fun _ => 1
  | true => Fin.val
def pace : Bool → ℕ
  | false => 8
  | true => 3
def rise : Bool → ℕ
  | false => 0
  | true => 1
abbrev top : Sail.J := 2
structure Equation (p q : Sail.Series) : Prop extends LakeCove71.Fraction 9 5 p q where
  last : (2:Sail.J) ∉ p.vars
variable {p q : Sail.Series}
namespace Equation
variable (h : Equation p q)
theorem move (i : Bool) (j : Sail.J) :
    WeightCap (axis i) (axis i j+rise i) (stride top j) := by
  rw [stride]
  split
  · refine ((WeightCap.var (w:=axis i) _).scal _).mono ?_
    cases i <;> simp [axis,rise]
  exact WeightCap.zero
theorem shift (i : Bool) {q : Sail.Series} (hc : WeightCap (axis i) n q) :
    WeightCap (axis i) (n+rise i) (along (stride top) q) := by
  apply ((hc.via (dotC_support q)).mono (Nat.le_add_right ..)).add
  apply WeightCap.sum
  intro j _
  exact hc.pd_mul j (move i j)
include h in
theorem denom (i : Bool) :
    WeightCap (axis i) (pace i - rise i) p := by
  cases i
  · exact WeightCap.of_total h.toFraction.den
  · exact h.dlo
include h in
theorem numer (i : Bool) :
    WeightCap (axis i) (axis i top + pace i) q := by
  cases i
  · exact WeightCap.of_total h.toFraction.num
  · exact h.nlo
def field (h : Equation p q) (i : Bool) : Motion (axis i) (pace i) K where
  base := p
  drift := along (stride top) p
  vector := fun j => if j=2 then q else p * stride top j
  low := (h.denom i).mono (Nat.sub_le ..)
  low' := (shift i (h.denom i)).mono (by cases i <;> decide)
  steps := by
    intro j
    split
    next he =>
      subst j
      exact h.numer i
    exact ((h.denom i).mul (move i j)).mono (by cases i <;> simp [rise,pace] <;> omega)
theorem path (h : Equation p q)
    (he : eval (Sail.jet g z) q = eval (Sail.jet g z) p * Polynomial.derivative (Sail.jet g z 2)) :
    (h.field false).Path (Sail.jet g z) := by
  constructor
  · apply LakeRidge71.along_at
    exact fun j hj => LakeCove71.move_eval g z j (fun he => h.last (he ▸ hj))
  intro j
  change eval (Sail.jet g z) (if j=2 then q else p * LakeCove71.move j) = eval (Sail.jet g z) p * _
  split
  next h₂ => subst j; exact he
  next h₂ => rw [map_mul,LakeCove71.move_eval g z j h₂]
end Equation
end Koala73.Slices.Orbit.Beck71
end
end

/- BeckLift71 -/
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
theorem extend {p : Sail.Forms} {d : J → ℕ} {l : Sail.J → ℕ} (h : WeightCap l n p)
    (hw : ∀ j : Sail.J, d j.castSucc ≤ 1200 * l j) :
    WeightCap d (1200*n) (rename Fin.castSucc p) := by
  apply (h.scale 1200).substitute (rename Fin.castSucc).toRingHom
  · intro c
    change WeightCap d 0 (rename Fin.castSucc (C c))
    rw [rename_C];exact WeightCap.const _
  intro i
  change WeightCap d (1200*l i) (rename Fin.castSucc (MvPolynomial.X i))
  rw [rename_X]
  exact (WeightCap.var (w:=d) _).mono (hw i)
theorem lift_cost {p : Sail.Forms} {e f : ℕ}
    (hd : WeightCap (fun _ => 1) e p) (hi : WeightCap Fin.val f p)
    (h₁ : 1200*e ≤ 16*n) (h₂ : 1200*f ≤ 6*n) (c : At) :
    ∃ Q : ProductRing, Q.totalDegree ≤ n ∧ tile Q = pull wt c (rename Fin.castSucc p) := by
  apply tile_lift
  · apply WeightCap.power (a:=fun _ => 1) (t:=wt) _ c
    exact (extend hd (by intro j;fin_cases j <;> decide)).mono h₁
  · apply WeightCap.power (a:=Fin.val) (t:=wt) _ c
    exact (extend hi (by intro j;fin_cases j <;> decide)).mono h₂
theorem down (g : Decoders) (z : K) : whereJet g z ∘ Fin.castSucc = Sail.atJet g z := by
  funext j
  fin_cases j <;> rfl
end Koala73.Slices.Orbit.Beck71
end
end

/- BeckRead71 -/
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
variable {p q : Sail.Series}
namespace Equation
variable (h : Equation p q)
open Screen TarnScreen71
def reader (j : ℕ) : Sail.Forms :=
  C (toGeneric (Polynomial.C (j.factorial : K)⁻¹)) *
    Sail.gen ((h.field false).follow (MvPolynomial.X 0) j)
theorem free (j : ℕ) (i : Bool) :
    (h.field false).follow (MvPolynomial.X 0) j = (h.field i).follow (MvPolynomial.X 0) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Motion.follow,Motion.follow,ih];rfl
theorem read_cost (j : ℕ) (i : Bool) :
    WeightCap (axis i) (1+j*pace i) (h.reader j) := by
  rw [reader,h.free j i]
  exact (((h.field i).follow_bound (m:=1) ((WeightCap.var _).mono (by cases i <;> decide)) j).mapped _).scal _
theorem read_path (he : eval (Sail.jet g z) q = eval (Sail.jet g z) p * Polynomial.derivative (Sail.jet g z 2)) (j : ℕ) (hj : j ≤ 131500) :
    eval (Sail.atJet g z) (h.reader j) =
      eval (Sail.atJet g z) (Sail.gen p) ^ j * toGeneric (Polynomial.hasseDeriv j (g z)) := by
  rw [reader,map_mul,eval_C,Sail.to_curve,Motion.follow_apply _ (h.path he),eval_X,Sail.jet0,Sail.to_curve,
    ←hasse_from_iterate (Early.fac7 (hj.trans_lt (by decide))),map_mul,map_pow,map_mul]
  unfold field
  ring
theorem costed (c : At) (l : Slots71) :
    ∃ Q : ProductRing, Q.totalDegree ≤ width71 3000 600 l ∧
      tile Q = pull wt c (rename Fin.castSucc (pack71 (Sail.gen p) h.reader l)) := by
  cases l with
  | none =>
    exact lift_cost ((h.denom false).mapped _) ((h.denom true).mapped _) (by decide) (by decide) c
  | some l =>
    exact lift_cost (h.read_cost l.val false) (h.read_cost l.val true)
      (by simp only [pace,width71];omega) (by simp only [pace,width71];omega) c
theorem bound (h : Equation p q) (hg : Pond71 r g t a) (hd : a ≤ 131500) (hs : u ⊆ t)
    (hv : ∀ z ∈ u, eval (Sail.jet g z) q = eval (Sail.jet g z) p * Polynomial.derivative (Sail.jet g z 2))
    (hn : ∀ z ∈ u, eval (Sail.jet g z) p ≠ 0) :
    u.card < 164450000000000000 := by
  by_contra! hl
  obtain ⟨V⟩ := grid hg hs hl
  have hc : OnCurve (Sail.atJet g) g V.labels (Sail.gen p) h.reader 131500 :=
    fun z hz _ hj => h.read_path (hv z (V.sub hz)) _ hj
  choose F hf he using fun l => h.costed V.c l
  have hx (y : At) (z : K) (hy : Geometry.project wt V.c y = whereJet g z) (l : Slots71) :
      eval (tilePoint y) (F l) = coords71 (Sail.atJet g) (Sail.gen p) h.reader z l := by
    rw [tile_eval,he,eval_pull,hy,eval_rename,down]
    rfl
  have h₁ (z : K) (hz : z ∈ V.labels) : eval (Sail.atJet g z) (Sail.gen p) ≠ 0 := by
    rw [Sail.to_curve]
    exact (map_ne_zero_iff _ injGeneric).mpr (hn z (V.sub hz))
  have h₂ (y : K) : ∃ z ∈ sees (Sail.atJet g) (Sail.gen p) V.labels, g z ≠ g y := by
    obtain ⟨z,hz,hne⟩ := V.different y
    exact ⟨z,mem_filter.mpr ⟨hz,h₁ z hz⟩,hne⟩
  have h₃ (v : Corners → Generic) (hh : v ∈ V.sample) : ∃ z ∈ V.labels, ∀ l,
      eval v (F l) = coords71 (Sail.atJet g) (Sail.gen p) h.reader z l := by
    obtain ⟨z,hz,y,rfl,hy⟩ := V.labelled v hh
    exact ⟨z,hz,hx y z hy⟩
  have h₄ (z : K) (hz : z ∈ V.labels) : ∃ v ∈ V.sample, ∀ l,
      eval v (F l) = coords71 (Sail.atJet g) (Sail.gen p) h.reader z l := by
    obtain ⟨y,hy,hy'⟩ := (mem_filter.mp hz).2
    exact ⟨_,hy,hx y z hy'⟩
  exact by_lift71 hg.toPacket hd hg.full (V.sub.trans hs) hc (s:=300) (by decide)
    (by decide : 3000 ≤ 10*300) (by decide : 600 ≤ 2*300) h₂ V.dense
    (by norm_num [rate]) hf h₃ h₄
end Equation
end Koala73.Slices.Orbit.Beck71
end
end
