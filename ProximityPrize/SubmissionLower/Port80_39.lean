import ProximityPrize.SubmissionLower.Far6978Chart
import ProximityPrize.SubmissionLower.R6960RetainedCompressionPureNodes

/-!
# The final height interval at agreement 179633

This adapts our compact Port79_39 proof with the two rectangles of the
independent r2wholek01 calculation (HIGH §6). The moment calculations are
from our Flat6979. The generic CRT, rectangular rank, Hasse shift, resultant
and compression arguments are due to SinatrasC and earlier contributors to
SubmissionLower at 26c6d073d738677eb8e5153916914e9453bd6ffc. They enter via
the compact Critical08 import and its dependencies.

Both rows are read on the original family. The first box gives a relation of
degree at most three. For each moving cubic the second box supplies a separate
cut. Keeping both axis bounds through the resultant gives the price
5 * (34 + 5*p) + 3 * (2253 + 45*p) = 340913036209.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 18000
set_option maxSynthPendingDepth 16
set_option maxHeartbeats 1800000

namespace Koala6980.Part39
noncomputable section
open Polynomial Finset
open K1 (K I p)
open K1_14 (L FX Seeds Jet Equation Shape shapeSum liftPoly seedEmbedding graphEval atX jetAt)
open K1_14_1 (PoleData CRTLift evaluated_shape nodeL MarkResidues)
open KoalaRect (area rectDebit rectRankFloor rectEvaluated rectEvaluated_le rectEvaluated_axis
  axisDegree axisDegree_le_iff axisDegree_mul)
open P1_7_1 (nodeRows groupedPoleMoment)
open Research6966.RectangularHelperShift (shifted)
open scoped Polynomial BigOperators

/-- No slope slot in either rectangle. The total seed cap is the sum of the axes. -/
def firstShape:Shape:= ⟨2,3,0,39⟩
def secondShape:Shape:= ⟨4,5,0,2298⟩
def firstBox:Fin 2 → ℕ:= ![34,5]
def secondBox:Fin 2 → ℕ:= ![2253,45]

private theorem first_nodes:nodeRows firstShape ≤ 786432:=by decide +kernel
private theorem second_nodes:nodeRows secondShape ≤ 2621440:=by decide +kernel
private theorem first_moment:groupedPoleMoment 3 0 ≤ 10:=by decide +kernel
private theorem second_moment:groupedPoleMoment 5 0 ≤ 35:=by decide +kernel

private theorem strip (b:ℕ) (v:ℕ → ℕ → ℕ) :
    (∑ q ∈ range (b+1),∑ j ∈ range (min q 0+1),v q j) =
      ∑ q ∈ range (b+1),v q 0:=by
  apply sum_congr rfl
  intro q _
  rw [show min q 0 = 0 by omega,sum_range_one]

-- Net rank after the node and pole costs is 43260 + 850 * (h - 33600).
private theorem first_volume (h:ℕ) (lo:33600 ≤ h) (hi:h ≤ 33949) :
    rectDebit h 786432 10 firstBox + 43260 ≤
      area firstBox * shapeSum firstShape (fun q j => 359266+j-q*(131071-h)):=by
  change 210*786432 + h*41*10 + 43260 ≤ 210 *
    (∑ q ∈ range (3+1),∑ j ∈ range (min q 0+1),(359266+j-q*(131071-h)))
  rw [strip 3 (fun q j => 359266+j-q*(131071-h))]
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.add_zero]
  omega

-- Each of the last 2*h weights may contribute 3 * 103684 cubic multiples.
-- Subtracting them still leaves 4508 + 852656 * (h - 33600).
private theorem second_volume (h:ℕ) (lo:33600 ≤ h) (hi:h ≤ 33949) :
    rectDebit h 2621440 35 secondBox + (311052 * (2*h) + 4508) ≤
      area secondBox * shapeSum secondShape (fun q j => 718532+j-q*(131071-h)):=by
  change 103684*2621440 + h*2300*35 + (311052 * (2*h) + 4508) ≤ 103684 *
    (∑ q ∈ range (5+1),∑ j ∈ range (min q 0+1),(718532+j-q*(131071-h)))
  rw [strip 5 (fun q j => 718532+j-q*(131071-h))]
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.add_zero]
  omega

section Rectangles
variable {h:ℕ} {D:PoleData h} (Crt:CRTLift D) (word:I → L)

/-- The second inequality includes the full cost of all late cubic multiples. -/
theorem rectangle_supply (lo:33600 ≤ h) (hi:h ≤ 33949) :
    43260 ≤ (∑ W ∈ range 359266,Module.finrank FX
        (rectEvaluated Crt word firstShape W firstBox)) ∧
    311052 * (2*h) + 4508 ≤ (∑ W ∈ range 718532,Module.finrank FX
        (rectEvaluated Crt word secondShape W secondBox)):=by
  have raw:h ≤ 131070:=by omega
  have small:h < p:=raw.trans_lt (by decide)
  constructor
  · have wide:K1_14_1.rawWidthCond h firstShape 359265:=by
      intro q hq j _
      change q ≤ 3 at hq
      exact (Nat.mul_le_mul_right (131071-h) hq).trans (by omega)
    have floor:=rectRankFloor (by omega:0 < h) raw small Crt word firstShape 359265
      firstBox (by decide) (by decide) wide first_nodes first_moment
    exact Nat.le_of_add_le_add_left ((first_volume h lo hi).trans floor)
  · have wide:K1_14_1.rawWidthCond h secondShape 718531:=by
      intro q hq j _
      change q ≤ 5 at hq
      exact (Nat.mul_le_mul_right (131071-h) hq).trans (by omega)
    have floor:=rectRankFloor (by omega:0 < h) raw small Crt word secondShape 718531
      secondBox (by decide) (by decide) wide second_nodes second_moment
    exact Nat.le_of_add_le_add_left ((second_volume h lo hi).trans floor)

private theorem first_row (lo:33600 ≤ h) (hi:h ≤ 33949) :
    ∃ P ∈ rectEvaluated Crt word firstShape 359265 firstBox,P ≠ 0:=by
  by_contra! zero
  have vanish: (∑ W ∈ range 359266,Module.finrank FX
      (rectEvaluated Crt word firstShape W firstBox)) = 0:=by
    apply sum_eq_zero
    intro W hw
    have lt:=mem_range.mp hw
    have bot:rectEvaluated Crt word firstShape W firstBox = ⊥ :=by
      apply bot_unique
      intro P hp
      exact (Submodule.mem_bot FX).mpr (zero P
        (Research6966.RectangularHelperShift.mono Crt word firstShape firstBox (by omega) hp))
    rw [bot,finrank_bot]
  have enough:= (rectangle_supply Crt word lo hi).1
  rw [vanish] at enough
  omega

private theorem row_caps {s:Shape} {W:ℕ} {U:Fin 2 → ℕ} {P:Jet}
    (mem:P ∈ rectEvaluated Crt word s W U) (nz:P ≠ 0) :
    P.leadingCoeff.natDegree + P.natDegree ≤ s.B ∧ P.natDegree ≤ s.J:=by
  have live: (P.coeff P.natDegree).coeff P.leadingCoeff.natDegree ≠ 0:=by
    rw [coeff_natDegree,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz)
  have caps:=evaluated_shape Crt word (rectEvaluated_le Crt word s W U mem) _ _ live
  exact ⟨caps.1,caps.2.1⟩

/-- If the top has a common moving cubic, each row at least one shift earlier
has two copies of the cubic. We use the rectangular shift itself, so the
prime is tested on the same axes as the rank floor. -/
private theorem multiple_rank {f:Equation} (irr:Irreducible f) (deg:f.natDegree = 3)
    (seed:K1_14_2.UsesSeed (C f))
    (common: ∀ P ∈ rectEvaluated Crt word secondShape 718531 secondBox,C f ∣ P)
    (W e:ℕ) (room:W + 2*h*e ≤ 718531) :
    Module.finrank FX (rectEvaluated Crt word secondShape W secondBox) ≤
      (6 - (e+1)*3) * 103684:=by
  let:UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let:UniqueFactorizationMonoid Equation:=Polynomial.uniqueFactorizationMonoid (D:=Seeds)
  let V:=rectEvaluated Crt word secondShape W secondBox
  have caps {P:Jet} (hp:P ∈ V) (nz:P ≠ 0) :
      P.leadingCoeff.natDegree + P.natDegree ≤ 5 ∧ P.natDegree ≤ 0:=
    row_caps Crt word (s:=secondShape) (W:=W) (U:=secondBox) hp nz
  have ci:Irreducible (C f:Jet):=
    (Polynomial.prime_C_iff.mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp irr)).irreducible
  have forced (P:Jet) (hp:P ∈ V) (nz:P ≠ 0) :
      f ^ (e+1-P.natDegree) ∣ P.leadingCoeff:=by
    have pr: (C f:Jet) ^ (e+1) ∣ P:=by
      refine P1_7_4_1.hasse_power (s:=secondShape) (e:=e) ci seed nz
        (evaluated_shape Crt word (rectEvaluated_le Crt word secondShape W secondBox hp))
        (by decide) ?_
      intro i a ha
      have le:= (Nat.add_le_add_left (Nat.mul_le_mul_left (2*h) ha) W).trans room
      exact common _ (Research6966.RectangularHelperShift.mono Crt word secondShape secondBox le
        (shifted Crt word (s:=secondShape) (W:=W) (U:=secondBox) hp i a))
    rw [← map_pow] at pr
    have eq:P.natDegree = 0:=Nat.eq_zero_of_le_zero (caps hp nz).2
    rw [eq,Nat.sub_zero]
    exact (C_dvd_iff_dvd_coeff _ _).mp pr P.natDegree
  -- The ordinary degree cap gives the auxiliary window of step 1 and cutoff 5.
  -- Only the slope-zero grade can contribute in this window.
  have bound:=KoalaRect.rectContact_finrank_le 1 5 0 (e+1) 3 5 secondBox (fun _ => 0)
    V irr.ne_zero deg.ge (by decide) caps
    (fun _ hp => rectEvaluated_axis Crt word (s:=secondShape) (W:=W) (U:=secondBox) hp)
    (fun _ hp nz => by
      rw [Nat.mul_one]
      exact (caps hp nz).1.trans (Nat.le_add_right ..))
    forced (by
      intro r
      unfold KoalaRect.rectSlots
      simp only [Nat.mul_zero,Nat.sub_zero]
      exact Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..))
  rw [sum_range_one] at bound
  simpa only [KoalaRect.rectSlots,Nat.mul_zero,Nat.sub_zero,
    show K1_14_4.gradeWidth 1 5 5 0 = 6 by decide,
    show (secondBox 0 + 1) * (secondBox 1 + 1) = 103684 by decide] using bound

theorem avoid_cubic (lo:33600 ≤ h) (hi:h ≤ 33949)
    {f:Equation} (irr:Irreducible f) (deg:f.natDegree = 3)
    (seed:K1_14_2.UsesSeed (C f)) :
    ∃ P ∈ rectEvaluated Crt word secondShape 718531 secondBox,¬ C f ∣ P:=by
  by_contra! common
  let rankAt:=fun W => Module.finrank FX (rectEvaluated Crt word secondShape W secondBox)
  have cap: (∑ W ∈ range 718532,rankAt W) ≤ 311052 * (2*h):=by
    have sum:=K1_14_4.sum_interval 718532 0 (718532-2*h) 0 311052 (Nat.zero_le _)
    rw [show 718532+0-(718532-2*h)-0 = 2*h by omega] at sum
    apply le_trans _ sum.le
    apply sum_le_sum
    intro W hw
    have lt:=mem_range.mp hw
    by_cases early:W + 2*h ≤ 718531
    · rw [ite_eq_right (by omega)]
      exact multiple_rank Crt word irr deg seed common W 1 (by omega)
    · rw [ite_eq_left (by omega)]
      exact multiple_rank Crt word irr deg seed common W 0 (by omega)
  exact (Nat.not_le_of_lt (Nat.lt_add_of_pos_right (by decide:0 < 4508)))
    ((rectangle_supply Crt word lo hi).2.trans cap)

end Rectangles

/-- Evaluation at the shifted label and the actual scalar polynomial. -/
def point (z:K) (S:K[X]):Equation →+* FX:=eval₂RingHom (graphEval z) (atX S)

def Roots (label:K → K) (s:K → K[X]) (T:Finset K) (f:Equation):Prop:=
  ∀ γ ∈ T,point (label γ) (s γ) f = 0

def Cuts (label:K → K) (s:K → K[X]) (T:Finset K):Prop:=
  ∀ f:Equation,Irreducible f → f.natDegree = 3 → K1_14_2.UsesSeed (C f) →
    ∃ g:Equation,¬ f ∣ g ∧ g.natDegree ≤ 5 ∧
      axisDegree g 0 ≤ 2253 ∧ axisDegree g 1 ≤ 45 ∧ Roots label s T g

section Family
variable {u:P1.Words} {del:Finset I} {M:P1.ModelAt 33949 u del}
  {Γ:Finset K} (F:P1.FamilyAt 179633 M Γ)

private theorem scalar_bound (γ:K) (hγ:γ ∈ Γ) :
    (F.scalar γ).natDegree ≤ 131071 + M.overhead.toNat:=by
  rcases (F.mark γ hγ).scalar_degree with z | le
  · simp [z]
  · change ((F.scalar γ).natDegree:ℤ) ≤ 131071 + M.overhead at le
    omega

private theorem overhead_bound (M:P1.ModelAt 33949 u del):M.overhead.toNat ≤ 33949:=by
  have ht:=M.height_bound
  unfold P1.ModelAt.overhead
  omega

private theorem word_data:RetainedShortening.Word 179633 165020 M.word F.scalar Γ:=by
  refine ⟨F.distinct,?_,?_⟩
  · intro γ hγ
    exact (scalar_bound F γ hγ).trans (Nat.add_le_add_left (overhead_bound M) 131071)
  · intro γ hγ
    let m:=F.mark γ hγ
    exact ⟨m.bad.support,m.bad.agreement,m.scalar_hits⟩

private theorem read_row {D:PoleData M.overhead.toNat} (Crt:CRTLift D)
    (regular: ∀ j i,(D.block j).eval (nodeL i) ≠ 0)
    (residues: ∀ γ ∈ Γ,MarkResidues D (M.label γ) (F.scalar γ))
    {s:Shape} (flat:s.J = 0) {W:ℕ} (weight:W < s.m * 179633)
    {U:Fin 2 → ℕ} {P:Jet}
    (hp:P ∈ rectEvaluated Crt (fun i => algebraMap K L (M.word i)) s W U)
    (nz:P ≠ 0) :
    P = C (P.coeff 0) ∧ P.coeff 0 ≠ 0 ∧ (P.coeff 0).natDegree ≤ s.B ∧
      (∀ z,axisDegree (P.coeff 0) z ≤ U z) ∧ Roots M.label F.scalar Γ (P.coeff 0):=by
  let word:=fun i => algebraMap K L (M.word i)
  have caps:=row_caps Crt word hp nz
  have slope:P.natDegree = 0:=Nat.eq_zero_of_le_zero (caps.2.trans_eq flat)
  have form:=eq_C_of_natDegree_eq_zero slope
  refine ⟨form,fun z => nz (by rw [form,z,map_zero]),?_,?_,?_⟩
  · rw [← slope,coeff_natDegree]
    exact (Nat.le_add_right ..).trans caps.1
  · intro z
    exact (axisDegree_le_iff ..).mpr (fun i => rectEvaluated_axis Crt word hp 0 i z)
  · intro γ hγ
    let m:=F.mark γ hγ
    have degree: (liftPoly (F.scalar γ)).natDegree ≤ 131071 + M.overhead.toNat:=by
      rw [liftPoly,natDegree_map]
      exact scalar_bound F γ hγ
    have hits (i) (hi:i ∈ m.bad.support) :
        (liftPoly (F.scalar γ)).eval (nodeL i) = word i:=by
      change ((F.scalar γ).map (algebraMap K L)).eval (algebraMap K L (K1.node i)) = _
      rw [Polynomial.eval_map_apply,m.scalar_hits i hi]
    have vanish:=P0_10_1.contact_vanish Crt word regular (M.label γ) (F.scalar γ)
      (residues γ hγ) degree m.bad.support m.bad.agreement hits s W weight P
      (rectEvaluated_le Crt word s W U hp)
    rw [form,jetAt,eval₂_C] at vanish
    exact vanish

/-- Both equations are produced on one chart with the original supports.
The second equation may depend on the chosen moving cubic. -/
theorem family_equations (lo:33600 ≤ M.overhead.toNat) :
    (∃ f:Equation,f ≠ 0 ∧ f.natDegree ≤ 3 ∧
      axisDegree f 0 ≤ 34 ∧ axisDegree f 1 ≤ 5 ∧ Roots M.label F.scalar Γ f) ∧
    Cuts M.label F.scalar Γ:=by
  have hi:=overhead_bound M
  obtain ⟨D,⟨Crt⟩,regular,residues⟩:=Lower6960.Far6978PoleChart.of_family M F
  let word:=fun i => algebraMap K L (M.word i)
  constructor
  · obtain ⟨P,mem,nz⟩:=first_row Crt word lo hi
    obtain ⟨_,pn,deg,axes,roots⟩:=read_row F Crt regular residues
      (s:=firstShape) rfl (W:=359265) (by decide) mem nz
    exact ⟨P.coeff 0,pn,deg,axes 0,axes 1,roots⟩
  · intro f irr deg seed
    obtain ⟨P,mem,avoid⟩:=avoid_cubic Crt word lo hi irr deg seed
    have nz:P ≠ 0:=fun z => avoid (by rw [z]; exact dvd_zero _)
    obtain ⟨form,_,degree,axes,roots⟩:=read_row F Crt regular residues
      (s:=secondShape) rfl (W:=718531) (by decide) mem nz
    refine ⟨P.coeff 0,?_,degree,axes 0,axes 1,roots⟩
    intro dvd
    apply avoid
    rw [form]
    exact map_dvd C dvd

end Family

private theorem split_roots {R A:Type} [CommRing R] [CommRing A] [IsDomain A]
    {T:Finset K} (ev:K → R →+* A) {q a:R}
    (marks: ∀ γ ∈ T,ev γ (q*a) = 0) :
    ∃ U V:Finset K,U ⊆ T ∧ V ⊆ T ∧ V.card + U.card = T.card ∧
      (∀ γ ∈ U,ev γ a = 0) ∧ (∀ γ ∈ V,ev γ q = 0):=by
  classical
  let U:=T.filter fun γ => ev γ a = 0
  have sub:U ⊆ T:=filter_subset _ _
  refine ⟨U,T \ U,sub,sdiff_subset,card_sdiff_add_card_eq_card sub,
    fun _ h => (mem_filter.mp h).2,?_⟩
  intro γ h
  obtain ⟨ht,out⟩:=mem_sdiff.mp h
  have eq:=marks γ ht
  rw [map_mul] at eq
  exact (mul_eq_zero.mp eq).resolve_right (fun z => out (mem_filter.mpr ⟨ht,z⟩))

section Prices
open RetainedShortening (Word)
open Lower6960.RetainedCompression (ordinate parameter view view_y view_z
  evaluate evaluate_view specialize height heightCap box_iff abscissa_le_height
  escape proper_cut_price integral_project)
open CurvatureSquares (Ordinate zView xView ordEval)

private theorem word_subset {w:I → K} {s:K → K[X]} {T U:Finset K}
    (word:Word 179633 165020 w s T) (sub:U ⊆ T) :
    Word 179633 165020 w s U:=
  ⟨word.distinct.mono sub,fun γ hγ => word.degree γ (sub hγ),
    fun γ hγ => word.hits γ (sub hγ)⟩

private theorem vote:CurvatureVotes.VoteScale 179633 165020 18:=
  Or.inl (by decide)

private theorem constant_integral {T:Finset K} {z:K → L}
    (inj:Set.InjOn z (T:Set K)) (s:K → K[X]) (P:Ordinate)
    (nz:P ≠ 0) (deg:P.natDegree = 0)
    (roots: ∀ γ ∈ T,ordEval (z γ) (liftPoly (s γ)) P = 0) :
    T.card ≤ (zView P).natDegree:=by
  have cn:P.coeff 0 ≠ 0:=by
    rw [← deg,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr nz
  let j:= (P.coeff 0).natDegree
  have live: (P.coeff 0).coeff j ≠ 0:=by
    rw [show j = (P.coeff 0).natDegree from rfl,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr cn
  apply (CurvatureSquares.root_count inj _ live _).trans
    ((CurvatureSquares.coeff_height (P.coeff 0) j).trans (CurvatureSquares.coeff_caps P 0).2)
  intro γ hγ
  have e:=roots γ hγ
  rw [eq_C_of_natDegree_eq_zero deg] at e
  simp only [ordEval,coe_eval₂RingHom,eval₂_C,coe_mapRingHom] at e
  have c:=congrArg (fun Q:L[X] => Q.coeff j) e
  simpa only [coeff_map,coe_evalRingHom,coeff_zero] using c

/-- The tall case uses the physical-height compression with caps 2e and 10v.
Only a root identity is needed, including on a fibre with a leading drop. -/
private theorem quadratic_price {w:I → K} {s:K → K[X]} {T:Finset K}
    (word:Word 179633 165020 w s T) {z:K → L} (inj:Function.Injective z)
    (P:Ordinate) (irr:Irreducible P) (two:P.natDegree = 2)
    (roots: ∀ γ ∈ T,ordEval (z γ) (liftPoly (s γ)) P = 0) :
    T.card ≤ 24 * (zView P).natDegree + 2:=by
  classical
  let q:=view.symm P
  have back:view q = P:=RingEquiv.apply_symm_apply view P
  have ir:Irreducible q:= (MulEquiv.irreducible_iff view.symm).mpr irr
  have y:q.degreeOf ordinate = 2:=by rw [← view_y,back,two]
  have v:q.degreeOf parameter = (zView P).natDegree:=by rw [← view_z,back]
  by_cases tall:heightCap 2 165020 < height 165020 q
  · let param (j:T):=z j.val
    let root (j:T):=liftPoly (s j.val)
    have degree (j:T): (root j).natDegree ≤ 165020:=by
      simpa only [root,liftPoly,natDegree_map_eq_of_injective (algebraMap K L).injective]
        using word.degree j.val j.property
    have on_q (j:T):evaluate (param j) (root j) q = 0:=by
      rw [evaluate_view,back]
      change (P.map (mapRingHom (evalRingHom (z j.val)))).eval (liftPoly (s j.val)) = 0
      rw [eval_map]
      exact roots j.val j.property
    obtain ⟨G,_,cut,box,_,on_G⟩:=
      escape param root 165020 (by decide) degree q ir.ne_zero (by decide:2 ≤ 2) y v on_q tall
    obtain ⟨gy,gz⟩:= (box_iff _ _ _).mp box
    have price:=proper_cut_price T z (fun γ => liftPoly (s γ)) inj.injOn q G ir cut
      (by decide:0 < 2) y v gy gz (fun j hj => on_q ⟨j,hj⟩) (fun j hj => on_G ⟨j,hj⟩)
    exact price.trans (Nat.le_add_right ..)
  · have hX: (xView P).natDegree ≤ heightCap 2 165020:=by
      rw [← back]
      exact (abscissa_le_height q 165020).trans (Nat.le_of_not_gt tall)
    have tame:2 * (xView P).natDegree < p:=
      (Nat.mul_le_mul_left 2 hX).trans_lt (by decide)
    have price:=CurvatureSquares.degree_two_count word (algebraMap K L) z inj.injOn
      (by decide) vote P irr two tame roots
    change T.card ≤ 18 * (zView P).natDegree + 2 at price
    omega

private theorem integral_factor {w:I → K} {s:K → K[X]} {T:Finset K}
    (word:Word 179633 165020 w s T) {z:K → L} (inj:Function.Injective z)
    (P:Ordinate) (irr:Irreducible P) (low:P.natDegree ≤ 2)
    (roots: ∀ γ ∈ T,ordEval (z γ) (liftPoly (s γ)) P = 0) :
    T.card ≤ 24 * (zView P).natDegree + P.natDegree:=by
  by_cases zero:P.natDegree = 0
  · have price:=constant_integral inj.injOn s P irr.ne_zero zero roots
    omega
  by_cases one:P.natDegree = 1
  · have price:=CurvatureSquares.irreducible_linear_node word (algebraMap K L) z inj.injOn
      (by decide) vote P irr one roots
    omega
  have two:P.natDegree = 2:=by omega
  rw [two]
  exact quadratic_price word inj P irr two roots

/-- Factor after clearing denominators. This also handles parameter-only
factors introduced by the integral representative. -/
theorem integral_low_count {w:I → K} {s:K → K[X]} {T:Finset K}
    (word:Word 179633 165020 w s T) {z:K → L} (inj:Function.Injective z)
    (P:Ordinate) :
    P ≠ 0 → P.natDegree ≤ 2 →
    (∀ γ ∈ T,ordEval (z γ) (liftPoly (s γ)) P = 0) →
    T.card ≤ 24 * (zView P).natDegree + P.natDegree:=by
  classical
  induction P using WfDvdMonoid.induction_on_irreducible generalizing T with
  | zero => intro nz; exact (nz rfl).elim
  | unit P unit =>
    intro _ _ roots
    have empty:T = ∅ :=by
      apply eq_empty_iff_forall_notMem.mpr
      intro γ hγ
      exact (unit.map (ordEval (z γ) (liftPoly (s γ)))).ne_zero (roots γ hγ)
    simp [empty]
  | mul a q an irr ih =>
    intro _ low roots
    obtain ⟨U,V,us,vs,sum,au,qv⟩:=
      split_roots (T:=T) (fun γ => ordEval (z γ) (liftPoly (s γ))) (q:=q) (a:=a) roots
    rw [natDegree_mul irr.ne_zero an] at low
    have left:=ih (word_subset word us) an (by omega) au
    have right:=integral_factor (word_subset word vs) inj q irr (by omega) qv
    rw [map_mul,natDegree_mul ((map_ne_zero_iff _ CurvatureSquares.zView_inj).mpr irr.ne_zero)
      ((map_ne_zero_iff _ CurvatureSquares.zView_inj).mpr an),natDegree_mul irr.ne_zero an]
    omega

def width (f:Equation):ℕ:=axisDegree f 0 + p * axisDegree f 1

private theorem low_price {w:I → K} {s:K → K[X]} {T:Finset K}
    (word:Word 179633 165020 w s T) {label:K → K} (inj:Function.Injective label)
    {f:Equation} (nz:f ≠ 0) (deg:f.natDegree ≤ 2) (small:axisDegree f 0 < p)
    (roots:Roots label s T f) :
    T.card ≤ 24 * width f + f.natDegree:=by
  obtain ⟨d,P,_,pn,de,wd,eq⟩:=integral_project f nz small
  let z:=fun γ => algebraMap K L (label γ)
  have zi:Function.Injective z:= (algebraMap K L).injective.comp inj
  have on_P (γ) (hγ:γ ∈ T):ordEval (z γ) (liftPoly (s γ)) P = 0:=by
    change P.eval₂ (mapRingHom (evalRingHom (z γ))) (liftPoly (s γ)) = 0
    rw [← eval_map]
    change (specialize P (algebraMap K L (label γ))).eval (liftPoly (s γ)) = 0
    apply IsFractionRing.injective L[X] FX
    rw [← Polynomial.eval_map_apply,eq,map_zero,eval_mul,eval_C,eval_map]
    exact mul_eq_zero.mpr (Or.inr (roots γ hγ))
  have price:=integral_low_count word zi P pn (de.trans_le deg) on_P
  exact price.trans (Nat.add_le_add (Nat.mul_le_mul_left 24 wd) de.le)

private theorem seed_only_price {s:K → K[X]} {T:Finset K} {label:K → K}
    (inj:Function.Injective label) {f:Equation} (nz:f ≠ 0) (deg:f.natDegree = 0)
    (small:axisDegree f 0 < p) (roots:Roots label s T f) :
    T.card ≤ width f:=by
  classical
  let z:=fun γ => seedEmbedding (label γ)
  have zi:Function.Injective z:=seedEmbedding.injective.comp inj
  have cn:f.coeff 0 ≠ 0:=by
    rw [← deg,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr nz
  rw [← card_image_of_injective T zi]
  apply K1_10.frobenius_coefficient_exception_count p (axisDegree f 0) (axisDegree f 1)
    (by decide) _ cn ((axisDegree_le_iff ..).mp le_rfl 0) small ((axisDegree_le_iff ..).mp le_rfl 0)
  intro x hx
  obtain ⟨γ,hγ,rfl⟩:=mem_image.mp hx
  have eq:=roots γ hγ
  change f.eval₂ (graphEval (label γ)) (atX (s γ)) = 0 at eq
  rw [eq_C_of_natDegree_eq_zero deg,eval₂_C] at eq
  exact eq

private theorem fixed_price {w:I → K} {s:K → K[X]} {T:Finset K} {label:K → K}
    (word:Word 179633 165020 w s T) {f:Equation} (nz:f ≠ 0)
    (fixed: ¬ K1_14_2.UsesSeed (C f)) (roots:Roots label s T f) :
    T.card ≤ f.natDegree:=by
  have coeff (i:ℕ):f.coeff i = MvPolynomial.C ((f.coeff i).coeff 0):=by
    apply MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
    by_contra ne
    apply fixed
    refine ⟨0,i,?_⟩
    rw [coeff_C_zero]
    exact Nat.pos_of_ne_zero ne
  have same (i:ℕ) (z:K):graphEval z (f.coeff i) = (f.coeff i).coeff 0:=by
    exact (congrArg (graphEval z) (coeff i)).trans (MvPolynomial.eval_C _)
  have pn:f.map (graphEval 0) ≠ 0:=by
    intro bad
    have eq:=congrArg (fun q:FX[X] => q.coeff f.natDegree) bad
    change (f.map (graphEval 0)).coeff f.natDegree = (0:FX[X]).coeff f.natDegree at eq
    rw [coeff_map,same,coeff_zero] at eq
    have van:=coeff f.natDegree
    rw [eq,map_zero,coeff_natDegree] at van
    exact (leadingCoeff_ne_zero.mpr nz) van
  have si:Set.InjOn (fun γ => atX (s γ)) (T:Set K):=
    K1_14_3.scalar_atX_injective.comp_injOn word.distinct
  apply (CurvatureSquares.root_count si _ pn _).trans natDegree_map_le
  intro γ hγ
  have eq:f.map (graphEval 0) = f.map (graphEval (label γ)):=by
    ext i
    rw [coeff_map,coeff_map,same,same]
  rw [eq,eval_map]
  exact roots γ hγ

private theorem resultant_nonzero {f g:Equation} (irr:Irreducible f)
    (pos:f.natDegree ≠ 0) (cut: ¬ f ∣ g):f.resultant g ≠ 0:=by
  let:UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let:=UniqueFactorizationMonoid.strongNormalizationMonoid (α:=Seeds)
  let:=UniqueFactorizationMonoid.toNormalizedGCDMonoid Seeds
  let φ:=algebraMap Seeds (FractionRing Seeds)
  have primitive:=irr.isPrimitive pos
  have ir:Irreducible (f.map φ):=
    primitive.irreducible_iff_irreducible_map_fraction_map.mp irr
  have cop:IsCoprime (f.map φ) (g.map φ):=
    ir.coprime_iff_not_dvd.mpr (fun dvd => cut (primitive.dvd_of_fraction_map_dvd_fraction_map dvd))
  intro bad
  apply Polynomial.resultant_ne_zero _ _ cop
  have inj:=IsFractionRing.injective Seeds (FractionRing Seeds)
  rw [natDegree_map_eq_of_injective inj,natDegree_map_eq_of_injective inj,
    Polynomial.resultant_map_map,bad,map_zero]

private theorem cubic_price {s:K → K[X]} {T:Finset K} {label:K → K}
    (inj:Function.Injective label) (cuts:Cuts label s T)
    {f:Equation} (irr:Irreducible f) (deg:f.natDegree = 3)
    (seed:K1_14_2.UsesSeed (C f)) (axis:axisDegree f 0 ≤ 34)
    (roots:Roots label s T f) :
    T.card ≤ 5 * width f + 3 * 95881791738:=by
  classical
  obtain ⟨g,cut,low,g0,g1,on_g⟩:=cuts f irr deg seed
  have pos:f.natDegree ≠ 0:=by omega
  have small:g.natDegree * axisDegree f 0 + f.natDegree * 2253 < p:=by
    have h:=Nat.mul_le_mul low axis
    exact (Nat.add_le_add h (Nat.mul_le_mul_right 2253 deg.le)).trans_lt (by decide)
  let z:=fun γ => seedEmbedding (label γ)
  have zi:Function.Injective z:=seedEmbedding.injective.comp inj
  have count:=Lower6960.ThirdPole.count_common p (by decide) f g
    (axisDegree f 0) (axisDegree f 1) 2253 45
    (fun j => ⟨(axisDegree_le_iff ..).mp le_rfl j,(axisDegree_le_iff ..).mp le_rfl j⟩)
    (fun j => ⟨(axisDegree_le_iff ..).mp g0 j,(axisDegree_le_iff ..).mp g1 j⟩)
    (Or.inl pos) (resultant_nonzero irr pos cut) small (T.image z) (by
      intro x hx
      obtain ⟨γ,hγ,rfl⟩:=mem_image.mp hx
      refine ⟨atX (s γ),?_,?_⟩
      · rw [eval_map]
        exact roots γ hγ
      · rw [eval_map]
        exact on_g γ hγ)
  rw [card_image_of_injective T zi,deg] at count
  apply count.trans
  have cap (i:Fin 2):=Nat.mul_le_mul_right (axisDegree f i) low
  apply (Nat.add_le_add (Nat.add_le_add_right (cap 0) (3*2253))
    (Nat.mul_le_mul_left p (Nat.add_le_add_right (cap 1) (3*45)))).trans_eq
  unfold width
  rw [show (95881791738:ℕ) = 2253 + p * 45 by decide]
  ring

/-- With at most three ordinate degrees, a moving cubic can occur only
once and all its complementary factors have degree zero. -/
private def charge (e v:ℕ):ℕ:=
  if e = 0 then v else if e = 3 then 5*v + 3*95881791738 else 24*v + e

private theorem charge_add {i j x y:ℕ} (grade:i+j ≤ 3) (size:x+y ≤ 10653532199) :
    charge i x + charge j y ≤ charge (i+j) (x+y):=by
  unfold charge
  split_ifs <;> omega

private theorem width_cap {f:Equation} (h0:axisDegree f 0 ≤ 34)
    (h1:axisDegree f 1 ≤ 5):width f ≤ 10653532199:=
  Nat.add_le_add h0 (Nat.mul_le_mul_left p h1)

private theorem width_mul {a q:Equation} (qn:q ≠ 0) (an:a ≠ 0) :
    width (q*a) = width q + width a:=by
  unfold width
  rw [axisDegree_mul qn an,axisDegree_mul qn an,Nat.mul_add]
  omega

private theorem restrict_cuts {T U:Finset K} {s:K → K[X]} {label:K → K}
    (cuts:Cuts label s T) (sub:U ⊆ T):Cuts label s U:=by
  intro f ir deg seed
  obtain ⟨g,cut,bound,x,y,on_g⟩:=cuts f ir deg seed
  exact ⟨g,cut,bound,x,y,fun γ hγ => on_g γ (sub hγ)⟩

private theorem factor_charge {w:I → K} {s:K → K[X]} {T:Finset K}
    (word:Word 179633 165020 w s T) {label:K → K} (inj:Function.Injective label)
    (cuts:Cuts label s T) {f:Equation} (irr:Irreducible f)
    (deg:f.natDegree ≤ 3) (axis:axisDegree f 0 ≤ 34) (roots:Roots label s T f) :
    T.card ≤ charge f.natDegree (width f):=by
  have small:axisDegree f 0 < p:=axis.trans_lt (by decide)
  by_cases zero:f.natDegree = 0
  · rw [charge,ite_eq_left zero]
    exact seed_only_price inj irr.ne_zero zero small roots
  by_cases cubic:f.natDegree = 3
  · rw [charge,ite_eq_right zero,ite_eq_left cubic]
    by_cases seed:K1_14_2.UsesSeed (C f)
    · exact cubic_price inj cuts irr cubic seed axis roots
    · have bound:=fixed_price word irr.ne_zero seed roots
      omega
  rw [charge,ite_eq_right zero,ite_eq_right cubic]
  exact low_price word inj irr.ne_zero (by omega) small roots

private theorem total_charge {w:I → K} {s:K → K[X]} {T:Finset K}
    (word:Word 179633 165020 w s T) {label:K → K} (inj:Function.Injective label)
    (cuts:Cuts label s T) (f:Equation) :
    f ≠ 0 → f.natDegree ≤ 3 → axisDegree f 0 ≤ 34 → axisDegree f 1 ≤ 5 →
    Roots label s T f → T.card ≤ charge f.natDegree (width f):=by
  classical
  let:UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let:UniqueFactorizationMonoid Equation:=Polynomial.uniqueFactorizationMonoid (D:=Seeds)
  induction f using WfDvdMonoid.induction_on_irreducible generalizing T with
  | zero => intro nz; exact (nz rfl).elim
  | unit f unit =>
    intro _ _ _ _ roots
    have empty:T = ∅ :=by
      apply eq_empty_iff_forall_notMem.mpr
      intro γ hγ
      exact (unit.map (point (label γ) (s γ))).ne_zero (roots γ hγ)
    simp [empty]
  | mul a q an irr ih =>
    intro _ deg x y roots
    obtain ⟨U,V,us,vs,sum,au,qv⟩:=
      split_roots (T:=T) (fun γ => point (label γ) (s γ)) (q:=q) (a:=a) roots
    have size:=width_cap x y
    rw [width_mul irr.ne_zero an] at size
    rw [natDegree_mul irr.ne_zero an] at deg
    rw [axisDegree_mul irr.ne_zero an] at x y
    have left:=ih (word_subset word us) (restrict_cuts cuts us)
      an (by omega) (by omega) (by omega) au
    have right:=factor_charge (word_subset word vs) inj (restrict_cuts cuts vs)
      irr (by omega) (by omega) qv
    rw [← sum,width_mul irr.ne_zero an,natDegree_mul irr.ne_zero an]
    exact (Nat.add_le_add right left).trans (charge_add deg size)

/-- Counting implication independent of the source of the two equations. -/
theorem count_of_equations {w:I → K} {s:K → K[X]} {T:Finset K}
    (word:Word 179633 165020 w s T) {label:K → K} (inj:Function.Injective label)
    (first: ∃ f:Equation,f ≠ 0 ∧ f.natDegree ≤ 3 ∧
      axisDegree f 0 ≤ 34 ∧ axisDegree f 1 ≤ 5 ∧ Roots label s T f)
    (cuts:Cuts label s T):T.card ≤ 340913036209:=by
  obtain ⟨f,nz,deg,x,y,roots⟩:=first
  apply (total_charge word inj cuts f nz deg x y roots).trans
  have bound:=width_cap x y
  unfold charge
  split_ifs <;> omega

end Prices

/-- The last window on an arbitrary anchored family. The upper endpoint
is a consequence of the model's own height budget. -/
theorem count {u:P1.Words} {del:Finset I} {M:P1.ModelAt 33949 u del}
    {Γ:Finset K} (F:P1.FamilyAt 179633 M Γ) (lo:33600 ≤ M.overhead.toNat) :
    Γ.card ≤ 340913036209:=by
  obtain ⟨first,cuts⟩:=family_equations F lo
  have inject:Function.Injective M.label:=fun _ _ eq => sub_left_inj.mp eq
  exact count_of_equations (word_data F) inject first cuts

/-- The signed lower endpoint suffices because the model bounds the height. -/
theorem allocated {u:P1.Words} {del:Finset I} {M:P1.ModelAt 33949 u del}
    {Γ:Finset K} (F:P1.FamilyAt 179633 M Γ) (lo:33600 ≤ M.overhead) :
    Γ.card ≤ 340913036209:=
  count F (by omega)

/-- Argument order for a signed window in the master reduction. -/
theorem window (u:P1.Words) (del:Finset I) (M:P1.ModelAt 33949 u del)
    (Γ:Finset K) (F:P1.FamilyAt 179633 M Γ)
    (lo:33600 ≤ M.overhead) (_hi:M.overhead ≤ 33949) :
    Γ.card ≤ 340913036209:=
  allocated F lo

/-- The list, rank, family and anchor charges fit even at the first height. -/
theorem window_budget (h:ℕ) (lo:33600 ≤ h) :
    56975027576757 + 72335352742478 + 340913036209 +
      2130706433 * ((33949 - h) / 2) + 33949 + 262144 + 1 ≤ 130022036570880 ∧
    130022036570880 ≤ 56975027576757 + 274923753083818330:=by
  omega


end
end Koala6980.Part39
