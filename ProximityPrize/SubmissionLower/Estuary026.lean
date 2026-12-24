-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Estuary025

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/- GlenRidge71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeRidge71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {k : ℕ}
local notation "J" => Fin (k+1)
local notation "Series" => MvPolynomial (Fin (k+1)) (Polynomial K)
local notation "Forms" => MvPolynomial (Fin (k+1)) Generic
local notation "At" => (Fin (k+1) → Generic)
variable {u : Finset K} {W : Scale k}
theorem glen_injective (h : Sprig71 r g t a) : Set.InjOn (atJet (k:=k) g) (t : Set K) := by
  intro x hx y hy he
  have hv : toGeneric (jet g x (0 : J)) = toGeneric (jet g y (0 : J)) := congrFun he 0
  rw [jet0,jet0] at hv
  exact h.inj hx hy (injGeneric hv)
theorem glen_selectOn (h : Sprig71 r g u a) (hs : t ⊆ u) (hr : W.room t.card) :
    ∃ j, 0 < j ∧ j ≤ k+1 ∧ ∃ V : SpaceSample W g t (W.rate j), dim V.P = j := by
  obtain ⟨c,T,hT,hp⟩ := full_fibres W.wpos W.wchar (t.image (atJet g))
  have hJ : Nat.card J = k+1 := by simp
  have hc : allowance W.rate (Nat.card J) < T.card := by
    rw [hJ,hT,card_image_of_injOn ((glen_injective h).mono (show (t : Set K) ⊆ (u : Set K) from fun _ hz => hs hz))]
    exact hr
  let p : ℕ → ℚ := fun i => allowance W.rate i
  have hr (i : ℕ) := W.rate_pos i
  have hpos (i : ℕ) : 0 < p i := by unfold p;exact_mod_cast allowance_pos W.rate hr i
  obtain ⟨P,hcl⟩ := select_profile (T := T) (b := p) (by simp [p,allowance]) hpos
    (by unfold p; exact_mod_cast hc)
  have hv : Concentrated (W.rate (dim P)) T P := by
    refine ⟨p,hpos,?_,hcl⟩
    change (allowance W.rate (dim P - 1) : ℚ) * W.rate (dim P) ≤ allowance W.rate (dim P)
    suffices hh : allowance W.rate (dim P - 1) * W.rate (dim P) = allowance W.rate (dim P)
      by exact_mod_cast hh.le
    conv => rhs; rw [← Nat.sub_add_cancel hcl.positive,allowance,Nat.sub_add_cancel hcl.positive]
  refine ⟨dim P,hcl.positive,hcl.upper.trans_eq hJ,⟨c,T,P,hv,?_⟩,rfl⟩
  intro x hx
  obtain ⟨z,hz,he⟩ := mem_image.mp (hp x hx)
  exact ⟨z,hz,he.symm⟩
theorem glen_sampleOn (h : Sprig71 r g u a) (hs : t ⊆ u) (hr : W.room t.card) {p : Series}
    (hn : p ≠ 0) (hc : WeightCap W.wt W.top p) (hv : ∀ z ∈ t, eval (jet g z) p = 0) :
    Nonempty (Cloud W g t) := by
  obtain ⟨j,hp,hs,V,hj⟩ := glen_selectOn h hs hr
  by_cases he : j = k+1
  · subst j
    have hl : ∀ v : SpaceSample W g t (W.rate (k+1)), dim v.P ≤ k := by
      rw [Scale.rate,ite_eq_left rfl]
      exact fun v => lower v hn hc hv
    have := hl V
    omega
  have hrate : W.rate j = W.budget := by rw [Scale.rate,ite_eq_right he,Scale.budget]
  rw [hrate] at V; exact ⟨V⟩
variable {V : Cloud W g t} {i : Fin (k+1)} {p : MvPolynomial (Fin (k+1)) (Polynomial K)}
theorem glen_excludeOn (h : Witness V i p) (hg : Glen71 r g u a) (hs : t ⊆ u) (hd : a ≤ 131500) : False := by
  let G := fun j => reader h j j
  have hv : Screen.OnCurve (atJet g) g V.labels (gate i p) G 131500 :=
    fun _ hz _ hj => reader_apply h le_rfl (hj.trans_lt (by decide)) hz
  apply GlenScreen71.ban71 hg.toSprig71 hd hg.full (fun _ hz => hs (V.sub hz)) hv (s := W.s) (m := W.base+k*W.rise) (n := 2*W.s)
    W.s_pos W.width le_rfl W.wsz (gate_cost h) (fun l _ => reader_cost h le_rfl)
    V.dense (by simp [Scale.budget]) W.wpos (c:=V.c) _ (fun _ hq _ hx => V.on hq hx)
    (gate_active h)
  intro y hy
  obtain ⟨z,hz,hx⟩ := V.proj y (mem_filter.mp hy).1
  exact ⟨z,mem_filter.mpr ⟨hz,y,hy,hx⟩,hx⟩
theorem weak_glen_excludeOn (hg : Glen71 r g u a) (hs : t ⊆ u) (hd : a ≤ 131500)
    (h : Regular V i p) : False := by
  rcases W.limit with hb|hsmall
  · let l : J := ⟨i.val+1,Nat.succ_lt_succ (h.next_index hb)⟩
    exact glen_excludeOn (carry h (l:=l) rfl) hg hs hd
  have he : Rule V i p := by
    refine ⟨h.cap.mono (Nat.le_add_left ..),?_,h.diff,h.last⟩
    intro z hz
    rw [curve_eq h.last]
    have hu := V.on h.zero hz
    rw [to_curve] at hu
    exact (map_eq_zero_iff _ injGeneric).mp hu
  exact glen_excludeOn (doubled he hsmall) hg hs hd
theorem glen_highestOn (hg : Glen71 r g u a) (hs : t ⊆ u) (hd : a ≤ 131500) (hr : W.room t.card)
    (hp : WeightCap W.wt (W.wt i+W.slack) p)
    (hmax : ∀ j ∈ p.vars, j.val ≤ i.val)
    (hdbl : i = Fin.last k ∨ 2*W.slack + W.rise ≤ 2*W.s)
    (hv : ∀ z ∈ t, eval (jet g z) p = 0) : i ∉ p.vars := by
  intro hi
  have hn : p ≠ 0 := by intro h; rw [h] at hi; simp [MvPolynomial.vars] at hi
  have hhi : WeightCap W.wt W.top p := hp.mono (Nat.add_le_add_right (W.wsz i) _)
  obtain ⟨V⟩ := glen_sampleOn hg.toSprig71 hs hr hn hhi hv
  have hq : WeightCap W.wt W.slack (pderiv i p) := (hp.pd _).mono (by omega)
  by_cases he : gen (pderiv i p) ∈ V.locus
  · have hdg : (gen p).totalDegree < 2130706433 := by
      refine lt_of_le_of_lt ?_ W.small
      apply Finset.sup_le
      intro e hmem
      have hu := (hhi.mapped toGeneric).decrease (fun _ => 1) W.wpos e hmem
      rwa [←Finsupp.degree_eq_weight_one] at hu
    have hn' : gen (pderiv i p) ≠ 0 := by
      rw [gen,←pderiv_map]
      exact active_partial hdg (by rwa [vars_map_of_injective _ injGeneric])
    obtain ⟨j,q,h⟩ := reduce V hn' he hq _ le_rfl
    exact weak_glen_excludeOn hg hs hd h
  have hx : Rule V i p := by
    refine ⟨hp,?_,he,hmax⟩
    intro z hz
    rw [curve_eq hmax]
    exact hv _ (V.sub hz)
  by_cases hsmall : 2*W.slack + W.rise ≤ 2*W.s
  · exact glen_excludeOn (doubled hx hsmall) hg hs hd
  obtain rfl := hdbl.resolve_right hsmall
  have ht : Affine V (Fin.last k) p :=
    ⟨hp,no_deriv hq (W.limit.resolve_right hsmall),hx.vanish,he⟩
  exact glen_excludeOn (top ht) hg hs hd
end Koala73.Slices.Orbit.LakeRidge71
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeRidge71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {k : ℕ}
local notation "J" => Fin (k+1)
local notation "Series" => MvPolynomial (Fin (k+1)) (Polynomial K)
local notation "Forms" => MvPolynomial (Fin (k+1)) Generic
local notation "At" => (Fin (k+1) → Generic)
variable {W : Scale k}
variable {V : Cloud W g t} {i : Fin (k+1)} {p : MvPolynomial (Fin (k+1)) (Polynomial K)}
variable {u : Finset K}
theorem glen_sparseOn (hg : Glen71 r g t a) (hs : u ⊆ t) (hd : a ≤ 131500)
    (hr : W.room u.card) (hbig : 2*W.slack+W.rise ≤ 2*W.s)
    (hp : WeightCap W.wt (W.base + W.slack) p)
    (hv : ∀ z ∈ u, eval (jet g z) p = 0) : p = 0 := by
  by_cases hh : p.vars.Nonempty
  · let j := p.vars.max' hh
    have h₁ : ∀ l ∈ p.vars, l.val ≤ j.val := fun l hl => show l ≤ j from le_max' _ _ hl
    have h₂ : W.base + W.slack ≤ W.wt j + W.slack :=
      Nat.add_le_add_right (Nat.le_add_right ..) _
    exact (glen_highestOn hg hs hd hr (hp.mono h₂) h₁ (Or.inr hbig) hv (max'_mem _ hh)).elim
  have he : p = C (p.coeff 0) :=
    vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp hh)
  have hu : 0 < u.card := by
    by_contra! hh
    simp [Scale.room,Nat.eq_zero_of_le_zero hh] at hr
  obtain ⟨z,hz⟩ := card_pos.mp hu
  have hc := hv z hz
  rw [he,eval_C] at hc
  rw [he,hc,map_zero]
theorem glen_margin {q : Ridge.Trio} (hg : Glen71 r g t a) (hs : u ⊆ t) (hd : a ≤ 131500)
    (hne : q ≠ 0) (ht : q.totalDegree ≤ 48) (hw : WeightCap Fin.val 1 q)
    (hv : ∀ z ∈ u, eval (jet g z) q = 0) : u.card < 72000000000000 := by
  by_contra! h
  exact hne (glen_sparseOn hg hs hd (edge_room h) (by decide)
    (weight_limit_at ht hw (by decide)) hv)
end Koala73.Slices.Orbit.LakeRidge71
end
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeRidge71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
variable {k : ℕ}
local notation "J" => Fin (k+1)
local notation "Series" => MvPolynomial (Fin (k+1)) (Polynomial K)
local notation "Forms" => MvPolynomial (Fin (k+1)) Generic
local notation "At" => (Fin (k+1) → Generic)
variable {W : Scale k}
variable {V : Cloud W g t} {i : Fin (k+1)} {p : MvPolynomial (Fin (k+1)) (Polynomial K)}
variable {u : Finset K}
theorem glen_top_cut71 (hg : Glen71 r g u a) (hsu : t ⊆ u) (hd : a ≤ 131500)
    (V : Cloud W g t)
    (hp : WeightCap W.wt (W.wt i+W.slack) p)
    (hmax : ∀ j ∈ p.vars, j.val ≤ i.val)
    (hs : 2*W.slack + W.rise ≤ 2*W.s)
    (hv : ∀ z ∈ t, eval (jet g z) p = 0) : i ∉ p.vars := by
  intro hi
  have hhi : WeightCap W.wt W.top p := hp.mono (Nat.add_le_add_right (W.wsz i) _)
  have hq : WeightCap W.wt W.slack (pderiv i p) := (hp.pd _).mono (by omega)
  by_cases he : gen (pderiv i p) ∈ V.locus
  · have hdg : (gen p).totalDegree < 2130706433 := by
      refine lt_of_le_of_lt ?_ W.small
      apply Finset.sup_le
      intro e hmem
      have hu := (hhi.mapped toGeneric).decrease (fun _ => 1) W.wpos e hmem
      rwa [←Finsupp.degree_eq_weight_one] at hu
    have hn' : gen (pderiv i p) ≠ 0 := by
      rw [gen,←pderiv_map]
      exact active_partial hdg (by rwa [vars_map_of_injective _ injGeneric])
    obtain ⟨j,q,h⟩ := reduce V hn' he hq _ le_rfl
    exact weak_glen_excludeOn hg hsu hd h
  have hx : Rule V i p := by
    refine ⟨hp,?_,he,hmax⟩
    intro z hz
    rw [curve_eq hmax]
    exact hv _ (V.sub hz)
  exact glen_excludeOn (doubled hx hs) hg hsu hd
end Koala73.Slices.Orbit.LakeRidge71
end
end

/- GlenCove71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeCove71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
open Sail (J Space Series Forms At Seg ProductRing group gen atJet jet jet0 to_curve)
variable {u : Finset K}
variable {W : Frame} {p q : Series}
variable {N : ℕ}
theorem glen_sampleRest (W : Frame) (hw : allowsRest W N) (hg : Glen71 r g t a) (hs : u ⊆ t)
    (hl : N ≤ u.card) : Nonempty (Grid W g u) := by
  obtain ⟨c,T,hT,hproj⟩ := full_fibres W.pos W.wchar (u.image (atJet g))
  have hji : Set.InjOn (atJet g) (t : Set K) := hg.toSprig71.strand_inj 2
  rw [card_image_of_injOn (hji.mono
    (show (u:Set K) ⊆ (t:Set K) from fun _ hx => hs hx))] at hT
  let p : ℕ → ℚ := fun i => (W.budget : ℚ)^i
  have hbudget : 0 < W.budget := Nat.mul_pos (by decide) W.spos
  have hp (i : ℕ) : 0 < p i := by unfold p;positivity
  have hc : W.budget^3 * 3 < T.card := by
    rw [hT]
    exact Nat.lt_of_lt_of_le hw (Nat.mul_le_mul_right _ hl)
  obtain ⟨P,hcl,_⟩ := Sail.bill.choose (T:=T) (p:=p) (by simp [p]) hp
    (by rw [Sail.axis_size];unfold p;exact_mod_cast hc)
  refine ⟨⟨c,T,P,⟨p,hp,?_,hcl⟩,?_⟩⟩
  · unfold p
    rw [←pow_succ,Nat.sub_add_cancel hcl.positive]
  · intro x hx
    obtain ⟨z,hz,he⟩ := mem_image.mp (hproj x hx)
    exact ⟨z,hz,he.symm⟩
namespace Travel
variable (M : Travel W)
open Screen
theorem glen_capRest (hw : allowsRest W N) (hg : Glen71 r g t a) (hd : a ≤ 131500) (hs : u ⊆ t)
    (hv : ∀ z ∈ u, (M.field 0).Path (jet g z))
    (hn : ∀ z ∈ u, eval (jet g z) M.base ≠ 0) : u.card < N := by
  by_contra! hl
  obtain ⟨V⟩ := glen_sampleRest W hw hg hs hl
  have hc : OnCurve (atJet g) g V.labels (Sail.gen M.base) M.reader 131500 :=
    fun z hz _ hj => M.read_path (hv z (V.sub hz)) _ hj
  choose F hf he using fun l => W.lift_cost (M.costed l) V.c
  have hx (y : At) (z : K) (hy : project W.wt V.c y = atJet g z) (l : GlenScreen71.Slots71) :
      eval (segPoint group y) (F l) = GlenScreen71.coords71 (atJet g) (Sail.gen M.base) M.reader z l := by
    rw [seg_eval,he,eval_pull,hy]
    rfl
  apply GlenScreen71.by_lift71 hg.toSprig71 hd hg.full (V.sub.trans hs) hc (s:=W.s) W.spos le_rfl le_rfl
    _ V.dense (by simp [Frame.budget]) hf
  · intro v hh
    obtain ⟨z,hz,y,rfl,hy⟩ := V.labelled v hh
    exact ⟨z,hz,hx y z hy⟩
  · intro z hz
    obtain ⟨y,hy,hy'⟩ := (mem_filter.mp hz).2
    exact ⟨_,hy,hx y z hy'⟩
  · intro y
    obtain ⟨z,hz,hne⟩ := V.different y
    refine ⟨z,mem_filter.mpr ⟨hz,?_⟩,hne⟩
    rw [Sail.to_curve]; exact (map_ne_zero_iff _ injGeneric).mpr (hn z (V.sub hz))
end Travel
namespace Drive
variable (h : Drive W p q)
include h
theorem glen_rejectRest (hr : allowsRest W N) (hg : Glen71 r g t a) (hd : a ≤ 131500) (hsu : u ⊆ t) (hl : N + 72000000000000 ≤ u.card)
    (hne : p ≠ 0) (ht : p.totalDegree ≤ 48) (hw : WeightCap Fin.val 1 p)
    (hv : ∀ z ∈ u, eval (jet g z) q =
      eval (jet g z) p * Polynomial.derivative (jet g z 2)) : False := by
  let U := u.filter fun z => eval (jet g z) p = 0
  have hu := LakeRidge71.glen_margin (u:=U) hg ((filter_subset _ _).trans hsu) hd hne ht hw
    (fun z hz => (mem_filter.mp hz).2)
  have he : (u \ U).card < N := by
    apply Travel.glen_capRest (drive h) hr hg hd (show u \ U ⊆ t from sdiff_subset.trans hsu)
    · exact fun z hz => h.path (hv _ (mem_sdiff.mp hz).1)
    · exact fun z hz he => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,he⟩)
  rw [card_sdiff_of_subset (show U ⊆ u from filter_subset _ _)] at he
  omega
end Drive
variable {f : Quad} {b w : ℕ}
theorem Fraction.glen_avoidRest (hr : allowsRest W N) (h : Fraction b w p q) (hs : Price W b w)
    (hg : Glen71 r g t a) (hd : a ≤ 131500) (hsu : u ⊆ t) (hl : N + 72000000000000 ≤ u.card)
    (hv : ∀ z ∈ u, eval (jet g z) q =
      eval (jet g z) p * Polynomial.derivative (jet g z 2)) : False := by
  have hw : WeightCap Fin.val 1 p := h.dlo.mono (by have := hs.cap;omega)
  have ht : p.totalDegree ≤ 48 := h.den.trans ((Nat.sub_le ..).trans hs.hi)
  have hh : Drive W p q := by
    refine ⟨hs.gain,hs.pace,?_,?_,low_index (ht.trans_lt (by decide)) hw (by decide)⟩
    · intro i
      fin_cases i
      · exact (((WeightCap.of_total h.den).scale _).decrease _ hs.x).mono hs.dx
      · exact ((h.dlo.scale _).decrease _ hs.y).mono hs.dy
    intro i
    fin_cases i
    · exact (((WeightCap.of_total h.num).scale _).decrease _ hs.x).mono hs.nx
    · exact ((h.nlo.scale _).decrease _ hs.y).mono hs.ny
  exact hh.glen_rejectRest hr hg hd hsu hl h.ne ht hw hv
theorem glen_blockedRest (hN : 1000000000000000 ≤ N) (hb : b≤16) (hi : w≤4) (hr : allowsRest W N) (hs : Price W b w) (hg : Glen71 r g t a) (hd : a ≤ 131500)
    (hsu : u ⊆ t) (hl : N + 72000000000000 ≤ u.card)
    (ht : f.totalDegree ≤ b) (hw : WeightCap Fin.val w f)
    (hv : ∀ z ∈ u, eval (LakeRidge71.jet g z) f = 0) : f = 0 := by
  by_cases hj : (3 : Fin 4) ∈ f.vars
  · obtain ⟨h,he⟩ := separate ht hs.hi hw hs.lo hs.cap hj
    exact (h.glen_avoidRest hr hs hg hd hsu hl fun z hz => he _ _ (hv z hz)).elim
  have he : shrink f = 0 := by
    apply LakeRidge71.glen_sparseOn hg hsu hd (roomRest (by omega : 1000000000000000 ≤ u.card)) (by decide)
      (LakeRidge71.weight_limit_at (shrink_degree (ht.trans hb)) (shrink_weight (hw.mono hi)) (by decide))
    intro z hz
    exact (shrink_eval hj g z).trans (hv z hz)
  rw [← unshrink hj,he,map_zero]
theorem glen_restA_limit (hg : Glen71 r g t a) (hd : a ≤ 131500)
    (hsu : u ⊆ t) (hl : 34531829982375001 ≤ u.card)
    (ht : f.totalDegree ≤ 14) (hw : WeightCap Fin.val 3 f)
    (hv : ∀ z ∈ u, eval (LakeRidge71.jet g z) f = 0) : f = 0 :=
  glen_blockedRest (N:=34459829982375001) (by decide) (by decide) (by decide)
    (by rw [allowsRest,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]; decide +kernel)
    restA_price hg hd hsu hl ht hw hv
theorem glen_restB_limit (hg : Glen71 r g t a) (hd : a ≤ 131500)
    (hsu : u ⊆ t) (hl : 68991659964750001 ≤ u.card)
    (ht : f.totalDegree ≤ 7) (hw : WeightCap Fin.val 4 f)
    (hv : ∀ z ∈ u, eval (LakeRidge71.jet g z) f = 0) : f = 0 :=
  glen_blockedRest (N:=68919659964750001) (by decide) (by decide) (by decide)
    (by rw [allowsRest,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]; decide +kernel)
    restB_price hg hd hsu hl ht hw hv
end Koala73.Slices.Orbit.LakeCove71
end
end

/- GlenPrice71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeCove71
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
open Sail (J Space Series Forms At Seg ProductRing group gen atJet jet jet0 to_curve)
variable {u : Finset K}
variable {f : Quad}
theorem glen_firthA_limit (hg : Glen71 r g t a) (hd : a ≤ 131500)
    (hsu : u ⊆ t) (hl : 9972000000000001 ≤ u.card)
    (ht : f.totalDegree ≤ 4) (hw : WeightCap Fin.val 3 f)
    (hv : ∀ z ∈ u, eval (LakeRidge71.jet g z) f = 0) : f = 0 :=
  glen_blockedRest (N:=9900000000000001) (by decide) (by decide) (by decide)
    (by rw [allowsRest,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]; decide +kernel)
    firthA_price hg hd hsu hl ht hw hv
end Koala73.Slices.Orbit.LakeCove71
end
set_option maxHeartbeats 2200000
set_option maxRecDepth 39000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Glen71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open LakeCount71
open Filtration.Third71
open Power71 (missed Maximal)
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k w q N : ℕ}
variable {f h q₀ : Forms}
variable {l B H b e : ℕ} {U₀ : Finset K}
theorem narrow (hg : Glen71 r g t a) (hd : a ≤ 131500)
    (hs : u ⊆ t) (hl : 200000000000001 ≤ u.card) {p : LakeCove71.Quad}
    (ht : p.totalDegree ≤ 44) (hw : WeightCap Fin.val 2 p)
    (hv : ∀ z ∈ u, eval (LakeRidge71.jet g z) p = 0) : p = 0 := by
  have hj : (3:Fin 4) ∉ p.vars :=
    LakeCove71.low_index (ht.trans_lt (by decide)) hw (by decide)
  let W := LakeCount71.lower 54 (by decide) (by decide)
  have hroom : W.room u.card := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right (∏ i, W.wt i) hl)
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
    decide +kernel
  have he : LakeCove71.shrink p = 0 := by
    apply LakeRidge71.glen_sparseOn hg hs hd hroom (by decide)
      (LakeRidge71.weight_limit_at (LakeCove71.shrink_degree ht) (LakeCove71.shrink_weight hw) (by decide))
    intro z hz
    exact (LakeCove71.shrink_eval hj g z).trans (hv z hz)
  rw [← LakeCove71.unshrink hj,he,map_zero]
end Koala73.Slices.Orbit.Glen71
end
end

/- GlenCount71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 39000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeCount71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k l B H C D b e n : ℕ}
variable {q f h : Forms}
open Power71 (missed Maximal)
variable {U₀ : Finset K}
theorem glen_count (hg : Glen71 r g t a) (hd : a ≤ 131500) (hs : u ⊆ t) (ht : u ⊆ U₀)
    (hq : q ≠ 0) (hc : cap H B q) (hv : ∀ z ∈ u, q ∈ thick (strand 3 g z) (k+1))
    (hf : f ≠ 0) (hfc : cap C D f) (hfv : ∀ z ∈ u, eval (strand 3 g z) f = 0)
    (hw : D + 5*C ≤ n) (hn : 27≤n) (hu : n≤300)
    (hp : 16*((n+3)*(n+3)*(n+12)) ≤ (n-13)*(n-13)*b*e)
    (hh : B+5*H < e*(k+1)) (he : 0 < e) (hb : e ≤ b)
    (hl : 24582 < b*(l+1)) (ho : Power71.Maximal g U₀ l h)
    (hout : ∀ z ∈ u, eval (strand 3 g z) h ≠ 0) :
    u.card * 1056 ≤ 235900*(n-13)*(235900*(n-13))*b*e := by
  by_contra! hx
  obtain ⟨p,hne,hsub,heq⟩ := descend_jet (Polynomial K) (RatFunc K) f hf
  have hv' : ∀ z ∈ u, eval (LakeRidge71.jet g z) p = 0 := fun z hz => heq _ (hfv z hz)
  have hdeg := (support_degree hsub).trans (degree_le hfc.1)
  have hwt : WeightCap Fin.val C p := fun i hi => hfc.2 i (hsub hi)
  by_cases hj : (3 : Fin 4) ∈ p.vars
  · let W := frame n hn hu
    have hsize : W.budget*W.budget*b*e < u.card * ∏ i, W.wt i := by
      rw [product]; exact hx
    obtain ⟨c,T,hcard,hT⟩ := full_fibres W.wpos W.wchar (u.image (strand 3 g))
    rw [card_image_of_injOn ((hg.toSprig71.strand_inj 3).mono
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
    exact LakeRidge71.glen_top_cut71 hg hs hd V (i:=3)
      (LakeRidge71.weight_limit_at hdeg hwt (by change 1*D+5*C≤16+(n-16); omega))
      (fun j _ => Nat.le_of_lt_succ j.isLt)
      (by change 2*(n-16)+5≤2*(n-13);omega) hv' hj
  have hz : LakeCove71.shrink p = 0 := by
    apply LakeRidge71.glen_sparseOn hg hs hd (room hn hu hp hx)
      (by change 2*n+5 ≤ 2*(n+3);omega)
      (LakeRidge71.weight_limit_at (LakeCove71.shrink_degree hdeg) (LakeCove71.shrink_weight hwt)
        (by change 1*D+5*C≤1+n;omega))
    intro z hz
    exact (LakeCove71.shrink_eval hj g z).trans (hv' z hz)
  apply hne
  rw [← LakeCove71.unshrink hj,hz,map_zero]
theorem glen_step (hg : Glen71 r g t a) (hd : a ≤ 131500) (hn : 27≤n) (hu : n≤221)
    (hp : 16*((n+3)*(n+3)*(n+12)) ≤ (n-13)*(n-13)*b*(n+1))
    (hb : n+1≤b) (hl : 24582 < b*(l+1)) (ho : Maximal g t l h)
    (hf : f ≠ 0) (hc : f.totalDegree + 5*weightedTotalDegree Fin.val f ≤ n) :
    (missed g t h).card * 1056 ≤
      (235900*(n-13))*(235900*(n-13))*b*(n+1) + (missed g (missed g t h) f).card * 1056 := by
  let u := missed g t h \ missed g (missed g t h) f
  have hs : u ⊆ t := sdiff_subset.trans (show missed g t h ⊆ t from filter_subset _ _)
  have hv : ∀ z ∈ u, eval (strand 3 g z) f = 0 := by
    intro z hz
    by_contra he
    exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,he⟩)
  have hw : cap (weightedTotalDegree Fin.val f) f.totalDegree f :=
    ⟨WeightCap.of_total le_rfl,Loom.highest _ _⟩
  have hu' : n≤300 := by omega
  have hcnt := LakeCount71.glen_count (h:=h) (l:=l) (b:=b) (k:=0) (e:=n+1) (n:=n) hg hd hs hs hf hw
    (fun z hz => thick_one.mpr (by rw [aeval_eq_eval];exact hv z hz)) hf hw hv
    hc hn hu' hp (by omega) (by omega) hb hl ho
    (fun z hz => (mem_filter.mp (mem_sdiff.mp hz).1).2)
  have hi : (missed g t h).card ≤ u.card + (missed g (missed g t h) f).card := by
    exact card_le_card_sdiff_add_card
  exact (Nat.mul_le_mul_right 1056 hi).trans (by rw [add_mul];exact Nat.add_le_add_right hcnt _)
theorem glen_short_end (hg : Glen71 r g t a) (hd : a ≤ 131072)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) (hs : U₀ ⊆ t) (ho : Maximal g U₀ l h)
    (hq : q ≠ 0) (hc : cap H B q) (hv : ∀ x ∈ pts g U₀, q ∈ thick x (k+1))
    (hp : 16*(265*265*274) ≤ 249*249*b*e)
    (hh : B + 5*H < e*(k+1)) (he : 0 < e) (hb : e ≤ b)
    (hl : 24582 < b*(l+1)) :
    (missed g U₀ h).card * 1056 ≤ 235900*249*(235900*249)*b*e := by
  obtain ⟨f,hf,hfc,hfv⟩ := hg.toSprig71.short_jet71 hd hm
  have ht : missed g U₀ h ⊆ U₀ := filter_subset _ _
  exact LakeCount71.glen_count (k:=k) (n:=262) hg (by omega) (ht.trans hs) ht hq hc
    (fun z hz => hv _ ⟨z,ht hz,rfl⟩) hf hfc
    (fun z hz => by rw [← aeval_eq_eval];exact hfv _ ⟨z,hs (ht hz),rfl⟩)
    (by decide) (by decide) (by decide) hp hh he hb hl ho (fun z hz => (mem_filter.mp hz).2)
end Koala73.Slices.Orbit.LakeCount71
end
end

/- GlenTight71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 39000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Canvas71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third71 LakeCount71
open Pivot71.Tail.Canvas (combined)
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a D W B w b m n : ℕ}
variable {u U₀ : Finset K} {k l H e : ℕ}
variable {q f h : Forms}
theorem glen_tight_count (hg : Glen71 r g t a) (hd : a ≤ 131500) (hs : u ⊆ t) (ht : u ⊆ U₀)
    (hq : q ≠ 0) (hc : cap H B q) (hv : ∀ z ∈ u, q ∈ thick (strand 3 g z) (k+1))
    (hf : f ≠ 0) (hfc : WeightCap (combined 5) n f) (hfv : ∀ z ∈ u, eval (strand 3 g z) f = 0)
    (hn : 27≤n) (hu : n≤300)
    (hh : B+5*H < e*(k+1)) (he : 0 < e) (hb : e ≤ b)
    (hl : 24582 < b*(l+1)) (ho : Power71.Maximal g U₀ l h)
    (hout : ∀ z ∈ u, eval (strand 3 g z) h ≠ 0) :
    u.card * 1056 ≤ 235900*(n+2)*(235900*(n+2))*b*e := by
  by_contra! hx
  obtain ⟨p,hne,hsub,heq⟩ := descend_jet (Polynomial K) (RatFunc K) f hf
  have hv' : ∀ z ∈ u, eval (LakeRidge71.jet g z) p = 0 := fun z hz => heq _ (hfv z hz)
  have hwt : WeightCap (combined 5) n p := fun i hi => hfc i (hsub hi)
  let W : LakeRidge71.Scale 3 := ⟨1,5,n-1,n+2,by decide,by omega,by omega,.inr (by omega),
    by omega,by omega,by decide⟩
  have hnz : 0 < u.card := by omega
  obtain ⟨j,hj,hmax⟩ : ∃ j ∈ p.vars, ∀ x ∈ p.vars, x.val ≤ j.val := by
    by_cases hh : p.vars.Nonempty
    · exact ⟨p.vars.max' hh,max'_mem _ hh,fun x hx => le_max' _ _ hx⟩
    have he := vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp hh)
    obtain ⟨z,hz⟩ := card_pos.mp hnz
    have hx := hv' z hz
    rw [he,eval_C] at hx
    exact (hne (by rw [he,hx,map_zero])).elim
  have hsize : W.budget*W.budget*b*e < u.card * ∏ i, W.wt i := by
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
    exact hx
  obtain ⟨c,T,hcard,hT⟩ := full_fibres W.wpos W.wchar (u.image (strand 3 g))
  rw [card_image_of_injOn ((hg.toSprig71.strand_inj 3).mono
    (show (u:Set K) ⊆ (t:Set K) from fun _ hx => hs hx))] at hcard
  rw [←hcard] at hsize
  obtain ⟨P,⟨hi⟩⟩ := UpperSelect71.choose hb he
    (by change 0 < 235900*(n+2);omega : 0 < W.budget) T hsize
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
  exact LakeRidge71.glen_top_cut71 hg hs hd V (i:=j)
    (hwt.mono (by change n ≤ 1+j.val*5+(n-1);omega))
    hmax (by change 2*(n-1)+5≤2*(n+2);omega) hv' hj
open Power71 (missed Maximal)
end Koala73.Slices.Orbit.Canvas71
end
end

/- GlenBudget71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Glen
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration Slab71 Module
open Slices Slices.Orbit Filtration.Third71 Pivot71.Tail
open scoped Polynomial Classical
variable {S T : Points} {t w q j k z y M R : ℕ} {h v : Forms}
variable {r : I → K}
def Fits (r : I → K) (S : Points) :=
  realized pins (fun i => pin (r i)) (toGeneric Polynomial.X) 131072 178469 S
attribute [local irreducible] srcCost low rows
theorem charge (hr : Fits r S) (hc : Cut S T t w q h)
    (hh : Block k T v) (hz : z ≤ weightedTotalDegree Fin.val v) (hy : y ≤ v.totalDegree)
    (hm : M≤1800) (hl : rows t w q k z y M ≤ 1004737268257868)
    (he : ∀ p : Forms, cap 3300 7649 p → (∀ x ∈ S, p ∈ thick x (M+1)) → p = 0) :
    False := by
  let f : ℕ → ℕ := fun i => if i < M then cost t w q k z y i else 0
  have eq : ∑ i ∈ range M, f i = rows t w q k z y M := by
    rw [rows_eq]
    exact sum_congr rfl (fun i hi => ite_eq_left (mem_range.mp hi))
  unfold Fits at hr
  have hb : srcCost 3 3300 7649 1018701052 131072 ≤
      262144 * 9696529893469012 + 47397 * rows t w q k z y M := by
    apply le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ Tuned.reduced) _)
    have hn : Fintype.card I = 262144 := IRSProfile.card_index
    rw [←hn,←eq]
    have cut := Pivot71.Tail.budget (x:=pins) (a:=toGeneric Polynomial.X) (m:=5708) (W:=3300) (B:=7649) (D:=131072) (E:=1018701052) (M:=M) (g:=47397) (y:=fun i => pin (r i)) pins_away f
    refine cut ?_ ?_
    case refine_2 => left; exact ite_eq_right (lt_irrefl M)
    intro i hi L hL
    have hp (p : Forms) := projected (x:=pins) (a:=toGeneric Polynomial.X) (p:=p) (W:=3300) (B:=7649) (m:=5708) (L:=L) (g:=47397) (t:=i) pins_away hr (by decide : 178469≤131072+47397)
      (by omega : L+1+47397*i≤5708*178469)
    by_cases h : i < M
    · rw [show f i = cost t w q k z y i from ite_eq_left h]
      exact hc.rank (by omega) hh hz hy (fun _ hu => hp _ hu)
    have hbot : (layer pins (fun i => pin (r i)) 3 5708 3300 7649 131072 (L+1)).map
        (face 3 (toGeneric Polynomial.X)).toLinearMap=⊥ := by
      apply eq_bot_iff.mpr
      intro p hp'
      have ht := hp _ hp'
      have heq := he p ht.1 (by rw [show M=i by omega]; exact ht.2)
      rw [heq];exact Submodule.zero_mem _
    rw [hbot,finrank_bot]
    exact Nat.zero_le _
  have hs := Tuned.source 131072 (by decide)
  omega
theorem deepCut (hc : Cut S T t w q h) (hr : Fits r S) (hm : M≤1800)
    (hl : rows t w q 0 0 0 M = R) (hx : R ≤ 1004737268257868) :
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
    (hl : rows t w q k z y M = R) (hx : R ≤ 1004737268257868)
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
end Koala73.Rest71.Glen
end
end

/- GlenBlock71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 39000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Glen71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open LakeCount71
open Filtration.Third71
open Power71 (missed Maximal)
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k w q N : ℕ}
variable {f h q₀ : Forms}
variable {l B H b e : ℕ} {U₀ : Finset K}
theorem block (hr : Rest71.Glen.Fits r (pts g t)) (hs : u ⊆ t) (k : ℕ) (hk : k≤155) :
    ∃ h, Slab71.Block k (pts g u) h ∧ Maximal g u k h := by
  obtain ⟨p,hp,hc,hv⟩ := Pivot71.Tail.Tuned.tight_high (k:=155) pins_away hr IRSProfile.card_index (by decide) (by unfold Pivot71.Tail.Tuned.Room; decide)
  apply Slab71.maximal (show k≤155 by omega) hp ⟨hc.1.mono (by decide),hc.2⟩
  rintro _ ⟨z,hz,rfl⟩
  exact thick_anti _ (by omega : k+1 ≤ 156) (hv _ ⟨z,hs hz,rfl⟩)
end Koala73.Slices.Orbit.Glen71
end
end

/- GlenCellsA71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Glen
open Finset Filtration Geometry Slab71 MvPolynomial
theorem deepA : rows 0 3 1 0 0 0 220 = 1002710561821298 := by decide +kernel
theorem priceA0 : rows 0 3 1 110 0 27 379 = 995633826288509 := by decide +kernel
theorem priceA2 : rows 0 3 1 110 2 21 452 = 1002597239876628 := by decide +kernel
theorem priceA3 : rows 0 3 1 110 3 17 528 = 1002448243149181 := by decide +kernel
theorem priceA4 : rows 0 3 1 110 4 11 534 = 1001392612184757 := by decide +kernel
theorem priceA5 : rows 0 3 1 110 5 2 481 = 1002784317264856 := by decide +kernel
end Koala73.Rest71.Glen
end
end

/- GlenCellsD71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Glen
open Finset Filtration Geometry Slab71 MvPolynomial
theorem deepD : rows 21 3 1 0 0 0 203 = 1002785649527102 := by decide +kernel
theorem priceD0 : rows 21 3 1 138 0 46 298 = 1002222862361687 := by decide +kernel
theorem priceD3 : rows 21 3 1 138 3 39 326 = 1003206297450052 := by decide +kernel
theorem priceD5 : rows 21 3 1 138 5 33 359 = 1003224409720122 := by decide +kernel
theorem priceD6 : rows 21 3 1 138 6 29 389 = 1003510270022213 := by decide +kernel
theorem priceD7 : rows 21 3 1 138 7 24 432 = 1003036190783957 := by decide +kernel
theorem priceD8 : rows 21 3 1 138 8 17 406 = 1003631486727091 := by decide +kernel
theorem priceD9 : rows 21 3 1 138 9 8 383 = 1004717613146563 := by decide +kernel
theorem priceD11 : rows 21 3 1 138 11 4 348 = 975711828253373 := by decide +kernel
end Koala73.Rest71.Glen
end
end

/- GlenCellsF71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Glen
open Finset Filtration Geometry Slab71 MvPolynomial
theorem priceF0 : layers U V 3 3300 8082 0 23 351 = 942720844359956 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceF3 : layers U V 3 3300 8082 3 17 475 = 945849146256010 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceF4 : layers U V 3 3300 8082 4 14 577 = 941839698127845 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceF5 : layers U V 3 3300 8082 5 9 660 = 936902329351505 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceF6 : layers U V 3 3300 8082 6 2 550 = 913777026312920 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
end Koala73.Rest71.Glen
end
end

/- GlenCellsG71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Glen
open Finset Filtration Geometry Slab71 MvPolynomial
theorem priceG0 : layers U V 3 3300 8082 0 20 404 = 1084621916756183 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceG3 : layers U V 3 3300 8082 3 14 577 = 1073293682819662 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceG4 : layers U V 3 3300 8082 4 10 808 = 1076323113324908 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceG5 : layers U V 3 3300 8082 5 2 660 = 1089903563875335 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
end Koala73.Rest71.Glen
end
end

/- GlenCellsI71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Glen
open Finset Filtration Geometry Slab71 MvPolynomial
theorem priceI0 : layers U V 3 3300 8082 0 41 197 = 527401401855785 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceI5 : layers U V 3 3300 8082 5 31 260 = 531490228891428 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceI7 : layers U V 3 3300 8082 7 25 323 = 531532059424350 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceI8 : layers U V 3 3300 8082 8 21 384 = 527983237004991 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceI9 : layers U V 3 3300 8082 9 15 366 = 527138148580686 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceI10 : layers U V 3 3300 8082 10 6 330 = 532381998976905 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
theorem priceI12 : layers U V 3 3300 8082 12 4 275 = 455247954034060 := by rw [Koala73.Slab71.layersWide_eq]; decide +kernel
end Koala73.Rest71.Glen
end
end

/- GlenCellsK71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Glen
open Finset Filtration Geometry Slab71 MvPolynomial
theorem deepK : rows 85 3 1 0 0 0 173 = 1002406374227474 := by decide +kernel
theorem priceK0 : rows 85 3 1 122 0 59 248 = 1001332304085935 := by decide +kernel
theorem priceK5 : rows 85 3 1 122 5 49 274 = 1001493593062340 := by decide +kernel
theorem priceK7 : rows 85 3 1 122 7 43 295 = 1004431447327237 := by decide +kernel
theorem priceK8 : rows 85 3 1 122 8 40 307 = 1003956667862477 := by decide +kernel
theorem priceK9 : rows 85 3 1 122 9 37 322 = 1001842809779316 := by decide +kernel
theorem priceK10 : rows 85 3 1 122 10 32 352 = 1003436577548902 := by decide +kernel
theorem priceK11 : rows 85 3 1 122 11 26 349 = 1004384767315044 := by decide +kernel
theorem priceK12 : rows 85 3 1 122 12 20 334 = 1002709661786603 := by decide +kernel
theorem priceK13 : rows 85 3 1 122 13 12 321 = 1002940183839215 := by decide +kernel
theorem priceK15 : rows 85 3 1 122 15 5 299 = 985519496242571 := by decide +kernel
end Koala73.Rest71.Glen
end
end

/- GlenCellsL71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Glen
open Finset Filtration Geometry Slab71 MvPolynomial
theorem deepL : rows 0 3 4 0 0 0 238 = 1004262659234030 := by decide +kernel
theorem priceL0 : rows 0 3 4 132 0 24 386 = 1000377694006941 := by decide +kernel
theorem priceL2 : rows 0 3 4 132 2 19 441 = 1000644495956262 := by decide +kernel
theorem priceL3 : rows 0 3 4 132 3 15 506 = 1004652016354560 := by decide +kernel
theorem priceL4 : rows 0 3 4 132 4 10 546 = 1002757444138751 := by decide +kernel
theorem priceL5 : rows 0 3 4 132 5 2 495 = 1004473899121759 := by decide +kernel
end Koala73.Rest71.Glen
end
end

/- GlenCellsM71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Glen
open Finset Filtration Geometry Slab71 MvPolynomial
theorem deepM : rows 0 4 8 0 0 0 390 = 1004337692962786 := by decide +kernel
theorem priceM0 : rows 0 4 8 292 0 44 394 = 965783210102188 := by decide +kernel
theorem priceM3 : rows 0 4 8 292 3 1 596 = 1004692646628531 := by decide +kernel
end Koala73.Rest71.Glen
end
end

/- GlenLimits71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 86000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Rest71.Glen
open Finset Filtration Geometry Slab71 MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Slices Slices.Orbit Filtration.Third71
variable {S T : Points} {k z y M R : ℕ} {h v : Forms} {r : I → K}
attribute [local irreducible] layers rows
theorem ban (hr : Fits r S) (hk : k ≤ 155) (hh : Block k S v)
    (hm : M ≤ 1800) (hst : 3300 < (M+1)*z ∨ 8082 < (M+1)*y)
    (hl : layers Slab71.U Slab71.V 3 3300 8082 z y M = R)
    (hx : k*6579786808758+R ≤ 1093031761484991)
    (hz : z ≤ weightedTotalDegree Fin.val v) (hy : y ≤ v.totalDegree) : False := by
  unfold Fits at hr
  have hn : Fintype.card I = 262144 := IRSProfile.card_index
  have ha := Pivot71.Tail.test hn pins_away hr hk hh hz hy hm hst
  rw [hl] at ha
  omega
theorem limitA (hr : Fits r S) (hc : Cut S T 0 3 1 h) (hh : Block 110 T v) :
    v.totalDegree+5*weightedTotalDegree Fin.val v ≤ 31 := by
  have ht : weightedTotalDegree Fin.val v ≤ 3*v.totalDegree :=
    Loom.cap_equiv.mpr (((WeightCap.of_total (p:=v) le_rfl).scale 3).decrease _
      (fun i => by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt))
  have h0 : weightedTotalDegree Fin.val v < 0 ∨ v.totalDegree < 27 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceA0 (by decide) (Nat.le_of_not_lt h₁))
  have h2 : weightedTotalDegree Fin.val v < 2 ∨ v.totalDegree < 21 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceA2 (by decide) (Nat.le_of_not_lt h₁))
  have h3 : weightedTotalDegree Fin.val v < 3 ∨ v.totalDegree < 17 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceA3 (by decide) (Nat.le_of_not_lt h₁))
  have h4 : weightedTotalDegree Fin.val v < 4 ∨ v.totalDegree < 11 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceA4 (by decide) (Nat.le_of_not_lt h₁))
  have h5 : weightedTotalDegree Fin.val v < 5 ∨ v.totalDegree < 2 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceA5 (by decide) (Nat.le_of_not_lt h₁))
  omega
theorem limitD (hr : Fits r S) (hc : Cut S T 21 3 1 h) (hh : Block 138 T v) :
    v.totalDegree+5*weightedTotalDegree Fin.val v ≤ 58 := by
  have ht : weightedTotalDegree Fin.val v ≤ 3*v.totalDegree :=
    Loom.cap_equiv.mpr (((WeightCap.of_total (p:=v) le_rfl).scale 3).decrease _
      (fun i => by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt))
  have h0 : weightedTotalDegree Fin.val v < 0 ∨ v.totalDegree < 46 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceD0 (by decide) (Nat.le_of_not_lt h₁))
  have h3 : weightedTotalDegree Fin.val v < 3 ∨ v.totalDegree < 39 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceD3 (by decide) (Nat.le_of_not_lt h₁))
  have h5 : weightedTotalDegree Fin.val v < 5 ∨ v.totalDegree < 33 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceD5 (by decide) (Nat.le_of_not_lt h₁))
  have h6 : weightedTotalDegree Fin.val v < 6 ∨ v.totalDegree < 29 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceD6 (by decide) (Nat.le_of_not_lt h₁))
  have h7 : weightedTotalDegree Fin.val v < 7 ∨ v.totalDegree < 24 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceD7 (by decide) (Nat.le_of_not_lt h₁))
  have h8 : weightedTotalDegree Fin.val v < 8 ∨ v.totalDegree < 17 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceD8 (by decide) (Nat.le_of_not_lt h₁))
  have h9 : weightedTotalDegree Fin.val v < 9 ∨ v.totalDegree < 8 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceD9 (by decide) (Nat.le_of_not_lt h₁))
  have h11 : weightedTotalDegree Fin.val v < 11 ∨ v.totalDegree < 4 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceD11 (by decide) (Nat.le_of_not_lt h₁))
  omega
theorem limitF (hr : Fits r S)  (hh : Block 21 S v) :
    v.totalDegree+5*weightedTotalDegree Fin.val v ≤ 33 := by
  have ht : weightedTotalDegree Fin.val v ≤ 3*v.totalDegree :=
    Loom.cap_equiv.mpr (((WeightCap.of_total (p:=v) le_rfl).scale 3).decrease _
      (fun i => by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt))
  have h0 : weightedTotalDegree Fin.val v < 0 ∨ v.totalDegree < 23 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceF0 (by decide) (Nat.le_of_not_lt h₁))
  have h3 : weightedTotalDegree Fin.val v < 3 ∨ v.totalDegree < 17 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceF3 (by decide) (Nat.le_of_not_lt h₁))
  have h4 : weightedTotalDegree Fin.val v < 4 ∨ v.totalDegree < 14 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceF4 (by decide) (Nat.le_of_not_lt h₁))
  have h5 : weightedTotalDegree Fin.val v < 5 ∨ v.totalDegree < 9 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceF5 (by decide) (Nat.le_of_not_lt h₁))
  have h6 : weightedTotalDegree Fin.val v < 6 ∨ v.totalDegree < 2 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceF6 (by decide) (Nat.le_of_not_lt h₁))
  omega
theorem limitG (hr : Fits r S)  (hh : Block 0 S v) :
    v.totalDegree ≤ 19 ∧ (5 ≤ weightedTotalDegree Fin.val v → v.totalDegree ≤ 1) ∧ weightedTotalDegree Fin.val v ≤ 4 ∧
    (3 ≤ weightedTotalDegree Fin.val v → v.totalDegree ≤ 13) ∧
    (4 ≤ weightedTotalDegree Fin.val v → v.totalDegree ≤ 9) := by
  have ht : weightedTotalDegree Fin.val v ≤ 3*v.totalDegree :=
    Loom.cap_equiv.mpr (((WeightCap.of_total (p:=v) le_rfl).scale 3).decrease _
      (fun i => by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt))
  have h0 : weightedTotalDegree Fin.val v < 0 ∨ v.totalDegree < 20 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceG0 (by decide) (Nat.le_of_not_lt h₁))
  have h3 : weightedTotalDegree Fin.val v < 3 ∨ v.totalDegree < 14 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceG3 (by decide) (Nat.le_of_not_lt h₁))
  have h4 : weightedTotalDegree Fin.val v < 4 ∨ v.totalDegree < 10 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceG4 (by decide) (Nat.le_of_not_lt h₁))
  have h5 : weightedTotalDegree Fin.val v < 5 ∨ v.totalDegree < 2 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceG5 (by decide) (Nat.le_of_not_lt h₁))
  omega
theorem limitI (hr : Fits r S)  (hh : Block 85 S v) :
    v.totalDegree+5*weightedTotalDegree Fin.val v ≤ 60 := by
  have ht : weightedTotalDegree Fin.val v ≤ 3*v.totalDegree :=
    Loom.cap_equiv.mpr (((WeightCap.of_total (p:=v) le_rfl).scale 3).decrease _
      (fun i => by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt))
  have h0 : weightedTotalDegree Fin.val v < 0 ∨ v.totalDegree < 41 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceI0 (by decide) (Nat.le_of_not_lt h₁))
  have h5 : weightedTotalDegree Fin.val v < 5 ∨ v.totalDegree < 31 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceI5 (by decide) (Nat.le_of_not_lt h₁))
  have h7 : weightedTotalDegree Fin.val v < 7 ∨ v.totalDegree < 25 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceI7 (by decide) (Nat.le_of_not_lt h₁))
  have h8 : weightedTotalDegree Fin.val v < 8 ∨ v.totalDegree < 21 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceI8 (by decide) (Nat.le_of_not_lt h₁))
  have h9 : weightedTotalDegree Fin.val v < 9 ∨ v.totalDegree < 15 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceI9 (by decide) (Nat.le_of_not_lt h₁))
  have h10 : weightedTotalDegree Fin.val v < 10 ∨ v.totalDegree < 6 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceI10 (by decide) (Nat.le_of_not_lt h₁))
  have h12 : weightedTotalDegree Fin.val v < 12 ∨ v.totalDegree < 4 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (ban hr (by decide) hh (by decide) (by decide) priceI12 (by decide) (Nat.le_of_not_lt h₁))
  omega
theorem limitK (hr : Fits r S) (hc : Cut S T 85 3 1 h) (hh : Block 122 T v) :
    v.totalDegree+5*weightedTotalDegree Fin.val v ≤ 81 := by
  have ht : weightedTotalDegree Fin.val v ≤ 3*v.totalDegree :=
    Loom.cap_equiv.mpr (((WeightCap.of_total (p:=v) le_rfl).scale 3).decrease _
      (fun i => by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt))
  have h0 : weightedTotalDegree Fin.val v < 0 ∨ v.totalDegree < 59 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceK0 (by decide) (Nat.le_of_not_lt h₁))
  have h5 : weightedTotalDegree Fin.val v < 5 ∨ v.totalDegree < 49 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceK5 (by decide) (Nat.le_of_not_lt h₁))
  have h7 : weightedTotalDegree Fin.val v < 7 ∨ v.totalDegree < 43 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceK7 (by decide) (Nat.le_of_not_lt h₁))
  have h8 : weightedTotalDegree Fin.val v < 8 ∨ v.totalDegree < 40 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceK8 (by decide) (Nat.le_of_not_lt h₁))
  have h9 : weightedTotalDegree Fin.val v < 9 ∨ v.totalDegree < 37 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceK9 (by decide) (Nat.le_of_not_lt h₁))
  have h10 : weightedTotalDegree Fin.val v < 10 ∨ v.totalDegree < 32 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceK10 (by decide) (Nat.le_of_not_lt h₁))
  have h11 : weightedTotalDegree Fin.val v < 11 ∨ v.totalDegree < 26 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceK11 (by decide) (Nat.le_of_not_lt h₁))
  have h12 : weightedTotalDegree Fin.val v < 12 ∨ v.totalDegree < 20 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceK12 (by decide) (Nat.le_of_not_lt h₁))
  have h13 : weightedTotalDegree Fin.val v < 13 ∨ v.totalDegree < 12 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceK13 (by decide) (Nat.le_of_not_lt h₁))
  have h15 : weightedTotalDegree Fin.val v < 15 ∨ v.totalDegree < 5 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceK15 (by decide) (Nat.le_of_not_lt h₁))
  omega
theorem limitL (hr : Fits r S) (hc : Cut S T 0 3 4 h) (hh : Block 132 T v) :
    v.totalDegree+5*weightedTotalDegree Fin.val v ≤ 29 := by
  have ht : weightedTotalDegree Fin.val v ≤ 3*v.totalDegree :=
    Loom.cap_equiv.mpr (((WeightCap.of_total (p:=v) le_rfl).scale 3).decrease _
      (fun i => by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt))
  have h0 : weightedTotalDegree Fin.val v < 0 ∨ v.totalDegree < 24 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceL0 (by decide) (Nat.le_of_not_lt h₁))
  have h2 : weightedTotalDegree Fin.val v < 2 ∨ v.totalDegree < 19 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceL2 (by decide) (Nat.le_of_not_lt h₁))
  have h3 : weightedTotalDegree Fin.val v < 3 ∨ v.totalDegree < 15 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceL3 (by decide) (Nat.le_of_not_lt h₁))
  have h4 : weightedTotalDegree Fin.val v < 4 ∨ v.totalDegree < 10 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceL4 (by decide) (Nat.le_of_not_lt h₁))
  have h5 : weightedTotalDegree Fin.val v < 5 ∨ v.totalDegree < 2 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceL5 (by decide) (Nat.le_of_not_lt h₁))
  omega
theorem limitM (hr : Fits r S) (hc : Cut S T 0 4 8 h) (hh : Block 292 T v) :
    v.totalDegree ≤ 43 ∧ weightedTotalDegree Fin.val v ≤ 2 := by
  have ht : weightedTotalDegree Fin.val v ≤ 3*v.totalDegree :=
    Loom.cap_equiv.mpr (((WeightCap.of_total (p:=v) le_rfl).scale 3).decrease _
      (fun i => by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt))
  have h0 : weightedTotalDegree Fin.val v < 0 ∨ v.totalDegree < 44 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceM0 (by decide) (Nat.le_of_not_lt h₁))
  have h3 : weightedTotalDegree Fin.val v < 3 ∨ v.totalDegree < 1 :=
    or_iff_not_imp_left.mpr fun h₁ => Nat.lt_of_not_ge
      (banCut hr hc hh (by decide) (by decide) priceM3 (by decide) (Nat.le_of_not_lt h₁))
  omega
end Koala73.Rest71.Glen
end
end

/- GlenBranches71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 39000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Glen71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open LakeCount71
open Filtration.Third71
open Power71 (missed Maximal)
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k w q N : ℕ}
variable {f h : Forms}
theorem fits (hg : Glen71 r g t a) (hd : a ≤ 131072)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) : Rest71.Glen.Fits r (pts g t) := by
    intro v hv
    obtain ⟨q,s,he,hq,hc,hh⟩ := hg.toSprig71.exactSample71 hm v hv
    exact ⟨q,s,he,hq.trans hd,hc,hh⟩
theorem branchD (hg : Glen71 r g t a) (hd : a ≤ 131072)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) (ho : Maximal g t 21 h)
    (hh : Slab71.Block 21 (pts g t) h) (hw : 3 ≤ weightedTotalDegree Fin.val h)
    (hq : 1 ≤ h.totalDegree) : (missed g t h).card ≤ 67761997928413210 := by
  have hr := fits hg hd hm
  have hs : missed g t h ⊆ t := filter_subset _ _
  have hc := cut hh hw hq
  obtain ⟨v,hv,hu⟩ := Glen71.block hr hs 138 (by decide)
  have hn := Rest71.Glen.limitD hr hc hv
  obtain ⟨p,hp,hpc,hpv⟩ := Rest71.Glen.deepCut hc hr (by decide) Rest71.Glen.deepD (by decide)
  have h1 := LakeCount71.glen_step (l:=21) (b:=1118) (n:=58) hg (by omega) (by decide) (by decide)
    (by decide) (by decide) (by decide) ho hv.1 hn
  have h2 := LakeCount71.glen_short_end (l:=138) (b:=177) (k:=203) (e:=105) hg hd hm hs hu hp hpc hpv
    (by decide) (by decide) (by decide) (by decide) (by decide)
  omega
end Koala73.Slices.Orbit.Glen71
end
end

/- GlenFloor71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 39000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Glen71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open LakeCount71
open Filtration.Third71
open Power71 (missed Maximal)
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k w q N : ℕ}
variable {f h : Forms}
theorem weight (h : Forms) : weightedTotalDegree Fin.val h ≤ 3*h.totalDegree :=
  Loom.cap_equiv.mpr (((WeightCap.of_total (p:=h) le_rfl).scale 3).decrease _
    (fun i => by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt))
end Koala73.Slices.Orbit.Glen71
end
end

/- GlenSlope71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
open Koala73.Square
theorem glen_second_cost71 {m n : ℕ} (hs : 173495193024837437 ≤ m) (hj : n ≤ 83675) :
    8+p*8+n*(1+p*1) ≤ m-173316889118321015 :=
  le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _)
      ((show 8+p*8+83675*(1+p*1) ≤ 173495193024837437-173316889118321015 by decide +kernel).trans
        (Nat.sub_le_sub_right hs 173316889118321015))
end Koala73.Slices.Orbit
end
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
open Koala73.Square
theorem glen_twice71 (h₀ : Koala71.Slices.Family u f s) (hsize : 173495193024837437 ≤ s.card) :
    ∃ t ⊆ s, ∃ P Q R, 173316889118321015 ≤ t.card ∧ Marked u f t P Q R := by
  have h : Family u f s :=
    ⟨h₀.deg,fun z hz => (show 176547 ≤ 178469 by decide).trans (h₀.mass z hz),h₀.bad⟩
  obtain ⟨e,he,hcard⟩ := Finset.exists_subset_card_eq
    (show criticalSize ≤ s.card from le_trans (by decide) hsize)
  have hh : Critical u f e := critical_of_size (h.sub he) hcard
  obtain ⟨G,P,Q,R,hg,hg',hr,he⟩ := Twin.reduce71 hh h
  have hbase := transfer_cost71 (le_trans (by decide) hsize)
  obtain ⟨v,hvsub,hv,h₁⟩ := remark71 (b:=133021931750570104) (n:=8+p*8) h hg hg' hr he univ (fun i _ ↦ mem_univ i)
    hbase le_rfl (fun i ↦ hr.cost u i s)
  obtain ⟨z,hz⟩ := card_pos.mp (lt_of_lt_of_le (by decide) hv)
  let J := univ \ zeros u f z
  have hj : J.card ≤ 83675 := by
    unfold J
    rw [card_sdiff_of_subset (subset_univ _),card_univ,IRSProfile.card_index]
    have hv : 178469 ≤ (zeros u f z).card := h₀.mass z (hvsub hz)
    exact (Nat.sub_le_sub_left hv 262144).trans (by decide +kernel)
  have hs (i : I) (hi : defect u P Q R i ≠ 0) : i ∈ J :=
    mem_sdiff.mpr ⟨mem_univ _,fun hm ↦ hi (h₁.marked z hz i hm)⟩
  have hb := glen_second_cost71 hsize hj
  obtain ⟨t,ht,hm,hm'⟩ := remark71 (b:=173316889118321015) (n:=1+p*1) h hg hg' hr he J hs hb (by decide)
    (fun i ↦ precise_cost h₁ i s)
  exact ⟨t,ht,P,Q,R,hm,hm'⟩
end Koala73.Slices.Orbit
end
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
theorem glen_coherent_many71 (h : Marked u f s P Q R) (hs : 173316889118321015 ≤ s.card) :
    ∃ t ⊆ s, 173316884856908147 ≤ t.card ∧ ∀ z ∈ t, Clean P Q z := by
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := affine h
  let D := drops s P ∪ drops s Q
  have hb := drops_bound ⟨h₁.le.trans (by decide),h₂⟩ h.red.lp s
  have hc := drops_bound ⟨h₃,h₄.le.trans (by decide)⟩ h.red.lq s
  have hd : D.card ≤ (1+p*1)+(1+p*1) :=
    (card_union_le ..).trans (Nat.add_le_add hb hc)
  refine ⟨s \ D,sdiff_subset,?_,?_⟩
  · refine le_trans ?_ (le_card_sdiff _ _)
    exact (show 173316884856908147 ≤ 173316889118321015 - ((1+p*1)+(1+p*1))
      by decide +kernel).trans ((Nat.sub_le_sub_right hs _).trans (Nat.sub_le_sub_left hd _))
  intro z hz
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hz
  unfold D at hn
  simp only [mem_union,drops,mem_filter,hs,true_and,not_or,not_not] at hn
  exact ⟨hn.1,hn.2,norm_identity h z⟩
theorem glen_clear_many71 (h : Marked u f s P Q R) (hs : 173316889118321015 ≤ s.card) :
    ∃ t ⊆ s, 173268438984718289 ≤ t.card ∧ ∀ z ∈ t, Clear P Q z := by
  obtain ⟨t,hs,ht,hc⟩ := glen_coherent_many71 h hs
  let D := t.filter (fun z => Twin.point z (deltaSeed P Q) = 0)
  obtain ⟨ha,hb⟩ := delta_cap h
  have he : encode (deltaSeed P Q) ≠ 0 :=
    fun hn => deltaSeed_ne h (encode_zero _ (ha.trans_lt (by decide)) hn)
  have hd : D.card ≤ 22737+p*22737 := by
    refine le_trans ?_ ((encode_degree _).trans (Nat.add_le_add ha (Nat.mul_le_mul_left _ hb)))
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero he Function.injective_id.injOn
    intro z hz
    change ((Polynomial.evalRingHom z).comp encode) (deltaSeed P Q) = 0
    rw [point_eq]
    exact (mem_filter.mp hz).2
  refine ⟨t \ D,Subset.trans sdiff_subset hs,le_trans ?_ (le_card_sdiff _ _),?_⟩
  · exact (show 173268438984718289 ≤ 173316884856908147 - (22737+p*22737)
      by decide +kernel).trans ((Nat.sub_le_sub_right ht _).trans (Nat.sub_le_sub_left hd _))
  intro z hz
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hz
  exact ⟨hc z hm,at_delta (hc z hm) (fun he => hn (mem_filter.mpr ⟨hm,he⟩))⟩
end Koala73.Slices.Orbit
end
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
variable {w y c : K} {T : Descent u f s t P Q R w} {C : Conductor T}
end Koala73.Slices.Orbit
end
end
