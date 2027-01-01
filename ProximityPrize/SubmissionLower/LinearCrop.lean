import ProximityPrize.SubmissionLower.AffineLinear
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import ProximityPrize.SubmissionLower.BevelInterpolation
import ProximityPrize.SubmissionLower.YCost18
import ProximityPrize.SubmissionLower.Slateord7_3
import ProximityPrize.SubmissionLower.Slateord5_16
import ProximityPrize.SubmissionLower.JetFacet
import ProximityPrize.SubmissionLower.OrdinaryGrid
import ProximityPrize.SubmissionLower.HarvestFive18
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{K:Type} [Field K][Algebra K Φ]
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{G A₀ P₀ Q₀ Δ W:MvPolynomial Coord E}
open GCDMonoid
variable{A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁:MvPolynomial Coord E}
variable{D₁ L L':Derivation ℤ Φ Φ}
variable{G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀:Φ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
local notation "SS" => (MvPolynomial.X 2 : MvPolynomial Coord E)
local notation "pd" => MvPolynomial.pderiv
def pathD(d:Derivation ℤ E E):=dr d 1 (after (E:=E) 2)
theorem Flow.chain(hf:Flow φ d₀ D₀)(P:MvPolynomial Coord E):
  D₀ (φ P)=φ (pathD d₀ P)+φ TT*φ (pd 2 P)+D₀ (φ TT)*φ (pd 3 P):=by
 induction P using MvPolynomial.induction_on with
 | C c=>
  rw[show φ (C c)=algebraMap E Φ c from φ.commutes c]
  simp only[pathD,dr_C,hf.start,pderiv_C,one_mul,map_zero,mul_zero,add_zero]
  exact(φ.commutes _).symm
 | add p q hp hq=>
  simp only[map_add,hp,hq]
  ring
 | mul_X p i hp=>
  have hv:D₀ (φ (MvPolynomial.X i))=φ (pathD d₀ (MvPolynomial.X i)) +
    φ TT*φ (pd 2 (MvPolynomial.X i))+D₀ (φ TT)*φ (pd 3 (MvPolynomial.X i)):=by
   fin_cases i<;>simp[pathD,dr_X,pderiv_X,after]
   · exact hf.next 0 Dp
   · exact hf.next 1 Dp
   · exact hf.next 2 Dp
  rw[map_mul,D₀.leibniz,smul_eq_mul,smul_eq_mul,hp,hv,(pathD d₀).leibniz,
   smul_eq_mul,smul_eq_mul,pderiv_mul,pderiv_mul]
  simp only[map_add,map_mul]
  ring
theorem Flow.short_chain(hf:Flow φ d₀ D₀)(hp:active P 2):
  D₀ (φ P)=φ (pathD d₀ P)+φ TT*φ (pd 2 P):=by
 rw[hf.chain,hp.silent (show(2:Coord)<3 by decide),map_zero,mul_zero,add_zero]
def middle(H:MvPolynomial Coord E):=pd 3 H-pd 3 (pd 3 H)*TT
def rootPart(H:MvPolynomial Coord E):=
 (H+H)-pd 3 (pd 3 H)*TT*TT-(middle H*TT+middle H*TT)
theorem quad_ranges(hh:WeightCap w₁ n H)(hw:2*w₁ 3≤n):
  WeightCap w₁ (n-2*w₁ 3) (pd 3 (pd 3 H))∧WeightCap w₁ (n-w₁ 3) (middle H) ∧
  WeightCap w₁ n (rootPart H):=by
 have ha:=((hh.pd 3).pd 3).mono (show n-w₁ 3-w₁ 3≤n-2*w₁ 3 by clear * - hw; omega)
 have ht:WeightCap w₁ (w₁ 3) TT:=WeightCap.var 3
 have hb:WeightCap w₁ (n-w₁ 3) (middle H):=(hh.pd 3).sub ((ha.mul ht).mono (by omega))
 have hl:=(hb.mul ht).mono (show n-w₁ 3+w₁ 3≤n by omega)
 exact⟨ha,hb,((hh.add hh).sub (((ha.mul ht).mul ht).mono (by omega))).sub (hl.add hl)⟩
theorem derivative_axis[CharP E 2130706433](hc:H.degreeOf 3<2130706433)
  (hd:pd 3 H=0):active H 2:=by
 intro i hi
 by_contra ht
 have he:i=3:=by omega
 subst i
 exact partial_drop hc (mem_vars_iff_degreeOf_ne_zero.mp hi) hd
theorem quad_active[CharP E 2130706433](hw:WeightCap Fin.val 6 H)(hb:H.totalDegree≤39):
  active (pd 3 (pd 3 H)) 0∧active (middle H) 2∧active (rootPart H) 2:=by
 obtain⟨h₁,h₂,h₃⟩:=quad_ranges hw Dp
 obtain⟨h₄,h₅,h₆⟩:=quad_ranges (WeightCap.of_total hb) Dp
 have ha:active (pd 3 (pd 3 H)) 0:=active_of_cap h₁
 have hb':active (middle H) 2:=by
  apply derivative_axis (lt_of_le_of_lt ((degreeOf_le_totalDegree _ _).trans (total_of_cap h₅)) Dp)
  rw[middle,map_sub,pderiv_mul,ha.silent (show(0:Coord)<3 by decide)]
  simp
 refine⟨ha,hb',derivative_axis (lt_of_le_of_lt
  ((degreeOf_le_totalDegree _ _).trans (total_of_cap h₆)) Dp) ?_⟩
 simp only[rootPart,map_sub,map_add,pderiv_mul,hb'.silent (show(2:Coord)<3 by decide),
  ha.silent (show(0:Coord)<3 by decide),pderiv_X_self]
 unfold middle
 ring
theorem val_axis(P:MvPolynomial Coord E)(i:Coord):
  i.val*P.degreeOf i≤P.weightedTotalDegree Fin.val:=by
 by_cases hn:P=0
 · simp[hn]
 obtain⟨ν,hν,hv⟩:=P.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun u=>u i)
 have he:=congrArg (Finsupp.weight (@Fin.val 4)) (Finsupp.single_add_erase i ν)
 rw[map_add,Finsupp.weight_single,smul_eq_mul] at he
 rw[degreeOf_eq_sup,hv,mul_comm]
 exact le_trans (Nat.le_add_right ..) <| he.le.trans <| Finset.le_sup (f:=Finsupp.weight Fin.val) hν
theorem affine_weight(hp:active P 1):
  P.weightedTotalDegree Fin.val≤P.degreeOf 1:=by
 refine Finset.sup_le fun ν hν=> ?_
 have he:ν 2=0:=by
  by_contra hn
  have:=hp 2 ((mem_vars_iff_mem_support _).mpr ⟨ν,hν,Finsupp.mem_support_iff.mpr hn⟩)
  contradiction
 have he':ν 3=0:=by
  by_contra hn
  have:=hp 3 ((mem_vars_iff_mem_support _).mpr ⟨ν,hν,Finsupp.mem_support_iff.mpr hn⟩)
  contradiction
 have hh:Finsupp.weight Fin.val ν=ν 1:=by
  rw[Finsupp.weight_eq_sum]
  simp[Fin.sum_univ_succ,he,he']
 rw[hh]
 exact degreeOf_le_iff.mp le_rfl _ hν
theorem univariate_degree(h:active P 0):P.weightedTotalDegree Fin.val=0:=by
 have hw:=affine_weight (h.weaken Dp)
 by_contra hn
 have:=h 1 (mem_vars_iff_degreeOf_ne_zero.mpr (by omega))
 contradiction
theorem short_decompose[CharP E 2130706433]
  (hp:active P 2)(hd:P.degreeOf 2≤1):
  active (pd 2 P) 1∧active (P-SS*pd 2 P) 1∧P=P-SS*pd 2 P+SS*pd 2 P:=by
 have he:(pd 2 P).degreeOf 2=0:=Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_sub_one ..).trans (by omega))
 have hs:active (pd 2 P) 1:=low_shorten (active_pd hp) he
 have hx:active SS 2:=by intro i hi;exact le_of_eq (by simpa using hi)
 refine⟨hs,low_shorten (kept_iff.mp ((kept_iff.mpr hp).sub ((kept_iff.mpr hx).mul
  (kept_iff.mpr (active_pd hp))))) ?_,by ring⟩
 have hc:=degreeOf_sub_le 2 P (SS*pd 2 P)
 have hr:=degreeOf_mul_le 2 SS (pd 2 P)
 rw[degreeOf_X_self,he] at hr
 by_contra hn
 apply partial_drop (by clear * - hd hc hr hn; omega:(P-SS*pd 2 P).degreeOf 2<2130706433) hn
 rw[map_sub,pderiv_mul,hs.silent (show(1:Coord)<2 by decide),pderiv_X_self]
 ring
theorem full_field(hφ:Fractions φ.toRingHom)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {x})
  (ht:axis φ 3∈IntermediateField.adjoin (base φ 2) {x})(y:Φ):
  y∈IntermediateField.adjoin (base φ 2) {x}:=by
 let L:=IntermediateField.adjoin (base φ 2) ({x}:Set Φ)
 have hc:floorRing φ≤L.toSubalgebra:=Algebra.adjoin_le (Set.singleton_subset_iff.mpr hs)
 have hu (i:Coord):axis φ i∈L:=by
  by_cases h:i=3
  · subst i;exact ht
  exact hc (floor_axis φ (by omega))
 have hv (P:MvPolynomial Coord E):φ P∈L:=by
  induction P using MvPolynomial.induction_on with
  | C e=>exact hc (floor_active φ (kept_iff.mp (WeightCap.const _)))
  | add P Q hP hQ=>rw[map_add];exact add_mem hP hQ
  | mul_X P i hP=>rw[map_mul];exact mul_mem hP (hu i)
 obtain⟨P,Q,hq,he⟩:=hφ y
 exact((eq_div_iff hq).mpr he.symm).symm ▸ div_mem (hv P) (hv Q)
end Aster71.Plane
end
end
section
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable {v:Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
variable {K:Type} [Field K] [Algebra K Φ]
variable {ι:Coord} {ν:Coord →₀ ℕ}
variable {d₀:Derivation ℤ E E} {D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable {G A₀ P₀ Q₀ Δ W:MvPolynomial Coord E}
open GCDMonoid
variable {A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁:MvPolynomial Coord E}
variable {D₁ L L':Derivation ℤ Φ Φ}
variable {G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀:Φ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
local notation "SS" => (MvPolynomial.X 2 : MvPolynomial Coord E)
local notation "pd" => MvPolynomial.pderiv
variable {R:MvPolynomial Coord E}
theorem Flow.linear_case [CharP Φ 2130706433] [CharP E 2130706433]
  (hp:Banner.principal φ H) (hφ:Fractions φ.toRingHom) (hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2) (hg:G.degreeOf 3=1)
  (hf:Flow φ d₀ D₀) (hz:D₀ z=0) (ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (ha:active A₀ 0) (ha':φ A₀≠0)
  (hb:active B₁ 2) (hb':B₁.weightedTotalDegree Fin.val≤3)
  (hΔ:active Δ 2) (hw:Δ.weightedTotalDegree Fin.val≤6)
  (h₁:(φ G)^2=φ Δ) (h₂:G=A₀*TT+B₁)
  (hdeg:Δ.degreeOf 2=1):
  pd 2 Δ∣(pd 1 (pd 2 Δ))^10:=by
 obtain⟨hl,hm,he⟩:=short_decompose hΔ hdeg.le
 let F:=pd 2 Δ
 let U:=Δ-SS*F
 have hn:φ F≠0:=low_ne hp hH (hl.weaken Dp) (partial_drop (by omega) (by omega))
 have hs₀:(φ G)^2=φ U+axis φ 2*φ F:=by
  rw[h₁];exact(congrArg φ he).trans (by rw[map_add,map_mul];rfl)
 let L:=IntermediateField.adjoin (base φ 2) ({φ G}:Set Φ)
 have hg₀:φ G∈L:=IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
 have hs':axis φ 2∈L:=by
  have hh:axis φ 2=((φ G)^2-φ U)/φ F:=(eq_div_iff hn).mpr (by rw[hs₀];ring)
  have hh₁:φ U∈L:=L.algebraMap_mem ⟨_,short_base φ hm⟩
  have hh₂:φ F∈L:=L.algebraMap_mem ⟨_,short_base φ hl⟩
  rw[hh]
  exact div_mem (sub_mem (pow_mem hg₀ 2) hh₁) hh₂
 have hv:floorRing φ≤L.toSubalgebra:=Algebra.adjoin_le (Set.singleton_subset_iff.mpr hs')
 have ht':axis φ 3∈L:=by
  have he:axis φ 3=(φ G-φ B₁)/φ A₀:=by
   rw[eq_div_iff ha',h₂,map_add,map_mul,add_sub_cancel_right,mul_comm];rfl
  rw[he];exact div_mem (sub_mem hg₀ (hv (floor_active φ hb)))
   (hv (floor_active φ (ha.weaken Dp)))
 have hB:=val_bound B₁
 obtain⟨h₃,h₄,h₅⟩:=short_decompose hb (by clear * - hb' hB; omega)
 have hv':φ G=φ A₀*D₀ (axis φ 2)+(φ (B₁-SS*pd 2 B₁)+axis φ 2*φ (pd 2 B₁)):=by
  rw[show D₀ (axis φ 2)=φ TT from hf.next 2 Dp,h₂,map_add,map_mul,map_sub,map_mul];unfold axis;ring
 have hx:WeightCap Fin.val 6 Δ:=Finset.sup_le_iff.mp hw
 have hx₀:WeightCap Fin.val 4 F:=hx.pd 2
 have hx₁:WeightCap Fin.val 6 U:=hx.sub ((WeightCap.var 2).mul hx₀)
 have ht₀:F.degreeOf 1≤4:=by simpa using (val_axis F 1).trans (show F.weightedTotalDegree Fin.val≤4 from Finset.sup_le_iff.mpr hx₀)
 have ht₁:U.degreeOf 1≤6:=by simpa using (val_axis U 1).trans (show U.weightedTotalDegree Fin.val≤6 from Finset.sup_le_iff.mpr hx₁)
 exact hf.linear_restriction hp hφ hH hd hg hz ht hs (full_field hφ hs' ht' z) ha
  (short_base φ h₄) (short_base φ h₃) hl hm ha' hn ht₀ ht₁ hs₀ hv'
theorem low_two (h:active P 1):P.degreeOf 2=0:=by
 by_contra hn
 have hh:=h 2 (mem_vars_iff_degreeOf_ne_zero.mpr hn)
 contradiction
theorem Flow.slope_price [CharP Φ 2130706433] [CharP E 2130706433]
  (hp:Banner.principal φ H) (hφ:Fractions φ.toRingHom) (hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2) (hg:G.degreeOf 3=1)
  (hf:Flow φ d₀ D₀) (hz:D₀ z=0) (ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (ha:active A₀ 0) (ha':φ A₀≠0)
  (hb:active B₁ 2) (hb':B₁.weightedTotalDegree Fin.val≤3)
  (hΔ:active Δ 2) (hw:Δ.weightedTotalDegree Fin.val≤6)
  (h₁:(φ G)^2=φ Δ) (h₂:G=A₀*TT+B₁)
  (hΔ':Δ=P*Q) (hn:Δ≠0)
  (hh:P.degreeOf 2<Q.degreeOf 2) (hsq:Squarefree P):
  P.weightedTotalDegree Fin.val≤2:=by
 have hdg:Δ.degreeOf 2=P.degreeOf 2+Q.degreeOf 2:=by
  rw[hΔ'] at hn ⊢
  exact degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)
 by_cases hu:2≤Δ.degreeOf 2
 · rw[hΔ'] at hn hu hw
   exact(affine_small hn hh hu hw).1
 have he:Δ.degreeOf 2=1:=by clear * - hh hdg hu; omega
 have hD:=hf.linear_case hp hφ hH hd hg hz ht hs ha ha' hb hb' hΔ hw h₁ h₂ he
 have h₀:active P 1:=low_shorten
  (low_factor (by rwa[←hΔ']) (by rwa[←hΔ']:P*Q≠0)).1 (by omega)
 have he':pd 2 Δ=P*pd 2 Q:=by
  rw[hΔ',pderiv_mul,h₀.silent (show(1:Coord)<2 by decide),zero_mul,zero_add]
 have hx:pd 2 Δ≠0:=partial_drop (by omega) (by omega)
 have hy:(pd 2 Δ).degreeOf 1≤4:=by
  have hh₀:WeightCap Fin.val 6 Δ:=Finset.sup_le_iff.mp hw
  have hh₁:WeightCap Fin.val 4 (pd 2 Δ):=hh₀.pd 2
  simpa using (val_axis (pd 2 Δ) 1).trans
   (show(pd 2 Δ).weightedTotalDegree Fin.val≤4 from Finset.sup_le_iff.mpr hh₁)
 rw[he'] at hD hx hy
 exact(affine_weight h₀).trans (short_factor hsq hx hy hD)
def transportD (d:Derivation ℤ E E) (A B:MvPolynomial Coord E):
  Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E):=
 A•pathD d-B•(pd 2).restrictScalars ℤ
theorem transportD_apply (d:Derivation ℤ E E) (A B F:MvPolynomial Coord E):
  transportD d A B F=A*pathD d F-B*pd 2 F:=rfl
theorem Flow.clear_transport (hp:Banner.principal φ H) (hφ:Fractions φ.toRingHom)
  (hH:φ (pd 3 H)≠0) (hf:Flow φ d₀ D₀) (hz:D₀ z=0)
  (ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (ha:active A₀ 0) (hb:active B₁ 2) (hΔ:active Δ 2)
  (hg:φ G≠0) (h₁:(φ G)^2=φ Δ) (h₂:G=A₀*TT+B₁):
  ∃Q:MvPolynomial Coord E,active Q 1∧Q≠0∧Δ∣(A₀*pathD d₀ Δ-B₁*pd 2 Δ)^2*Q:=by
 have hw:active (A₀*pathD d₀ Δ-B₁*pd 2 Δ) 2:=kept_iff.mp
  ((kept_iff.mpr (mult_active (ha.weaken Dp) hΔ.shifted)).sub
   (kept_iff.mpr (mult_active hb (active_pd hΔ))))
 have hb':active (A₀+A₀) 2:=
  kept_iff.mp ((kept_iff.mpr (ha.weaken Dp)).add (kept_iff.mpr (ha.weaken Dp)))
 have hc':active (-(pd 2 Δ)) 2:=
  kept_iff.mp ((kept_iff.mpr (active_pd hΔ)).neg)
 apply hf.clear_square hp hφ hH hz ht hs hg hΔ hw (floor_active φ hb') (floor_active φ hc') h₁
 have hv:=congrArg D₀ h₁
 rw[sq,D₀.leibniz,smul_eq_mul,hf.short_chain hΔ] at hv
 rw[map_sub,map_mul,map_mul,map_add,map_neg]
 have hg':=congrArg φ h₂
 rw[map_add,map_mul] at hg'
 linear_combination -φ A₀*hv+φ (pd 2 Δ)*hg'
theorem Flow.quotients [CharP Φ 2130706433] [CharP E 2130706433]
  (hp:Banner.principal φ H) (hφ:Fractions φ.toRingHom) (hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2) (hg:G.degreeOf 3=1) (hg':φ G≠0)
  (hf:Flow φ d₀ D₀) (hz:D₀ z=0) (ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (ha:active A₀ 0) (ha':φ A₀≠0)
  (hb:active B₁ 2) (hb':B₁.weightedTotalDegree Fin.val≤3)
  (hΔ:active Δ 2) (hw:Δ.weightedTotalDegree Fin.val≤6)
  (h₁:(φ G)^2=φ Δ) (h₂:G=A₀*TT+B₁)
  (h₃:Δ=B₁^2-A₀*C₁):
  ∃R P Q U V:MvPolynomial Coord E,R∣A₀∧Δ=P*(R*Q) ∧
   0<Q.degreeOf 2∧P.weightedTotalDegree Fin.val≤2 ∧
   U*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ∧Q*V=pathD d₀ Δ*B₁-pd 2 Δ*C₁:=by
 obtain⟨W,hW,hnW,hsq⟩:=hf.clear_transport hp hφ hH hz ht hs ha hb hΔ hg' h₁ h₂
 have h₀:A₀≠0:=fun h=>ha' (by rw[h,map_zero])
 have hn:Δ≠0:=fun h=>pow_ne_zero 2 hg' (h₁.trans (by rw[h,map_zero]))
 obtain⟨R,P,Q,U,V,hr,hrel,he,hdiv,hu,hv⟩:=
  common_sheet (B₁:=B₁) (C₁:=C₁) (W:=W) (F₁:=pd 2 Δ) (L₁:=pathD d₀ Δ) h₀
   (by rwa[←h₃]) (by rwa[←h₃])
 rw[←h₃] at he
 have htop:P.degreeOf 2<(R*Q).degreeOf 2:=hf.half hp hφ hH hz ht hs hg'
  (by rwa[he]) hW hnW (h₁.trans (congrArg φ he.symm)) (quadratic_out hp hd hg) hdiv
 have hn':P*(R*Q)≠0:=he.symm ▸ hn
 have hrq:=right_ne_zero_of_mul hn'
 have hu':U*(R*Q)=transportD d₀ A₀ B₁ (P*(R*Q)):=by rw[he,transportD_apply,hu]
 have hs':=radical_velocity (left_ne_zero_of_mul hn') hrq hrel hu'
 have hw':=hf.slope_price hp hφ hH hd hg hz ht hs ha ha' hb hb' hΔ hw h₁ h₂ he.symm hn htop hs'
 refine⟨R,P,Q,U,V,hr,he.symm,?_,hw',hu,hv⟩
 have hz':R.degreeOf 2=0:=by
  obtain⟨T,hT⟩:=hr
  have hh:=low_two (ha.weaken Dp)
  rw[hT] at hh h₀
  rw[degreeOf_mul_eq (left_ne_zero_of_mul h₀) (right_ne_zero_of_mul h₀)] at hh
  omega
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hrq) (right_ne_zero_of_mul hrq),hz'] at htop
 omega
end Aster71.Plane
end
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable {v:Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
variable {K:Type} [Field K] [Algebra K Φ]
variable {ι:Coord} {ν:Coord →₀ ℕ}
variable {d₀:Derivation ℤ E E} {D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable {G A₀ P₀ Q₀ Δ W:MvPolynomial Coord E}
open GCDMonoid
variable {A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁:MvPolynomial Coord E}
variable {D₁ L L':Derivation ℤ Φ Φ}
variable {G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀:Φ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
local notation "SS" => (MvPolynomial.X 2 : MvPolynomial Coord E)
local notation "pd" => MvPolynomial.pderiv
variable {R:MvPolynomial Coord E}
variable {U₂ V₂ J₂:MvPolynomial Coord E}
def headRise (d:Derivation ℤ E E) (A B:MvPolynomial Coord E):=
 pathD d A*TT+(pathD d B+TT*pd 2 B)
def numerator (d:Derivation ℤ E E) (A B R P U V:MvPolynomial Coord E):=
 R*U*TT+V-2*(P*R)*headRise d A B
theorem numerator_formula (he:Δ=P*(R*Q))
  (hu:U₂*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ)
  (hv:Q*V₂=pathD d₀ Δ*B₁-pd 2 Δ*C₁):
  Q*numerator d₀ A₀ B₁ R P U₂ V₂ =
   pathD d₀ Δ*(A₀*TT+B₁)-pd 2 Δ*(B₁*TT+C₁)-2*Δ*headRise d₀ A₀ B₁:=by
 unfold numerator
 linear_combination TT*hu+hv+2*headRise d₀ A₀ B₁*he
theorem Flow.velocity (hf:Flow φ d₀ D₀)
  (ha:active A₀ 0) (hA:φ A₀≠0) (hb:active B₁ 2) (hΔ:active Δ 2)
  (h₁:φ G^2=φ Δ) (h₂:G=A₀*TT+B₁)
  (hg:φ G≠0) (h₃:Δ=B₁^2-A₀*C₁)
  (he:Δ=P*(R*Q))
  (hu:U₂*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ)
  (hv:Q*V₂=pathD d₀ Δ*B₁-pd 2 Δ*C₁):
  φ (numerator d₀ A₀ B₁ R P U₂ V₂)=φ (2*A₀*(P*R))*D₀ (φ TT):=by
 have hn:φ Δ≠0:=h₁ ▸ pow_ne_zero 2 hg
 have hnQ:φ Q≠0:=fun h=>hn (by rw[he,map_mul,map_mul,h,mul_zero,mul_zero])
 have hr:φ (headRise d₀ A₀ B₁)=D₀ (φ G)-φ A₀*D₀ (φ TT):=by
  rw[h₂,map_add,map_mul,map_add,D₀.leibniz,smul_eq_mul,smul_eq_mul,
   hf.short_chain (ha.weaken Dp),hf.short_chain hb,ha.silent (show(0:Coord)<2 by decide)]
  simp only[headRise,map_add,map_mul,map_zero]
  ring
 have h₅:=congrArg D₀ h₁
 rw[sq,D₀.leibniz,smul_eq_mul,hf.short_chain hΔ] at h₅
 apply mul_left_cancel₀ hnQ
 rw[←map_mul,numerator_formula he hu hv,←h₂,map_sub,map_sub,map_mul,map_mul,
  map_mul,map_mul,hr]
 have h₆:Q*(2*A₀*(P*R))=2*A₀*Δ:=by rw[he];ring
 rw[←mul_assoc (φ Q),←map_mul φ Q,h₆,map_mul,map_mul]
 have h₂':=congrArg φ h₂
 rw[map_add,map_mul] at h₂'
 have h₃':=congrArg φ h₃
 rw[map_sub,map_pow,map_mul] at h₃'
 have h₇:φ (B₁*TT+C₁)= -φ G*φ TT:=by
  apply mul_left_cancel₀ hA
  rw[map_add,map_mul]
  linear_combination h₁+h₃'-(φ G+φ B₁)*h₂'
 rw[h₇,show φ 2=2 by rw[map_ofNat]]
 linear_combination -φ G*h₅+2*D₀ (φ G)*h₁
def swift (d:Derivation ℤ E E) (R S:MvPolynomial Coord E):Motion E Coord where
 D:=R
 R:=dr d 1 (after 3) R
 v:=fun i=>if i=3 then S else R*after 3 i
 value:=0
theorem swift_small (d:Derivation ℤ E E) (hD:WeightCap w₁ a R)
  (hV:WeightCap w₁ (w₁ 3+s) V₂) (h:a+t≤ s)
  (hc:w₁ 0≤ s)
  (hw:∀i,WeightCap w₁ (w₁ i+t) (after 3 i:MvPolynomial Coord E)):
  (swift d R V₂).Small w₁ s:=by
 refine⟨hD.mono (by omega),(dr_cap d 1 (after 3)
  (WeightCap.one.mono (Nat.zero_le _)) hw hD).mono h,?_,hc⟩
 intro i
 simp only[swift]
 split
 · subst i;exact hV
 exact(hD.mul (hw i)).mono (by omega)
theorem weight_cancel (hq:Q≠0) (hh:WeightCap w₁ (Q.weightedTotalDegree w₁+n) (Q*P)):
  WeightCap w₁ n P:=by
 by_cases hp:P=0
 · rw[hp];exact WeightCap.zero
 have he:(Q*P).weightedTotalDegree w₁≤Q.weightedTotalDegree w₁+n:=
  Finset.sup_le_iff.mpr hh
 rw[weightedTotalDegree_mul _ _ _ hq hp] at he
 exact Finset.sup_le_iff.mp (Nat.le_of_add_le_add_left he:P.weightedTotalDegree w₁≤n)
theorem fast_size
  (he:Δ=P*(R*Q)) (hn:Δ≠0)
  (hu:U₂*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ)
  (hv:Q*V₂=pathD d₀ Δ*B₁-pd 2 Δ*C₁)
  (ha:WeightCap w₁ (b-2*w₁ 3) A₀) (hb:WeightCap w₁ (b-w₁ 3) B₁)
  (hc:WeightCap w₁ b C₁)
  (hpr:WeightCap w₁ a (P*R)) (h₀:2*w₁ 3≤b) (h₁:w₁ 2+t=w₁ 3)
  (h₂:a+(b-2*w₁ 3)+t≤ s) (h₃:w₁ 0≤ s)
  (h₄:w₁ 2≤Δ.weightedTotalDegree w₁)
  (hw:∀i,WeightCap w₁ (w₁ i+t) (after 3 i:MvPolynomial Coord E)):
  (swift d₀ (2*A₀*(P*R)) (numerator d₀ A₀ B₁ R P U₂ V₂)).Small w₁ s:=by
 let k:=Δ.weightedTotalDegree w₁
 have hD:WeightCap w₁ k Δ:=Finset.sup_le_iff.mp le_rfl
 have next (i:Coord):WeightCap w₁ (w₁ i+t) (after 2 i:MvPolynomial Coord E):=by
  by_cases h:i<2
  · simpa only[after,dite_eq_left h,dite_eq_left (show i<3 by omega)] using hw i
  simp only[after,dite_eq_right h];exact WeightCap.zero
 have hS {n} {F:MvPolynomial Coord E} (h:WeightCap w₁ n F):
   WeightCap w₁ (n+t) (pathD d₀ F):=dr_cap d₀ _ _ (WeightCap.one.mono (Nat.zero_le _)) next h
 have htwo:WeightCap w₁ 0 (2:MvPolynomial Coord E):=by
  simpa only[map_ofNat] using WeightCap.const (w:=w₁) (2:E)
 have he':Δ=P*R*Q:=by rw[he,mul_assoc]
 have hm:P*R*Q≠0:=he' ▸ hn
 have hq:=right_ne_zero_of_mul hm
 have hk:k≤Q.weightedTotalDegree w₁+a:=by
  unfold k
  rw[he',weightedTotalDegree_mul _ _ _ (left_ne_zero_of_mul hm) hq,add_comm]
  exact Nat.add_le_add_left (show(P*R).weightedTotalDegree w₁≤a from Finset.sup_le_iff.mpr hpr) _
 have hx:WeightCap w₁ (w₁ 3) TT:=WeightCap.var 3
 have hkg:w₁ 2≤k:=h₄
 have hr:WeightCap w₁ (b-w₁ 2) (headRise d₀ A₀ B₁):=
  (((hS ha).mul hx).mono (by omega)).add (((hS hb).mono (by clear * - h₀ h₁; omega)).add
   ((hx.mul (hb.pd 2)).mono (by clear * - h₀ h₁; omega)))
 refine swift_small d₀ (((htwo.mul ha).mul hpr).mono (show 0+(b-2*w₁ 3)+a≤a+(b-2*w₁ 3) by omega))
  (weight_cancel hq ?_) h₂ h₃ hw
 rw[numerator_formula he hu hv]
 exact((((hS hD).mul (((ha.mul hx).mono (by omega)).add hb)).mono (by clear * - h₀ h₁ h₂ hk; omega)).sub
  (((hD.pd 2).mul (((hb.mul hx).mono (by omega)).add hc)).mono (by clear * - h₀ h₁ h₂ h₄ hk; omega))).sub
   (((htwo.mul hD).mul hr).mono (by clear * - h₀ h₁ h₂ hk; omega))
structure Rapid (d:Derivation ℤ E E) (H:MvPolynomial Coord E) (b:ℕ)
  (R V:MvPolynomial Coord E):Prop where
 lower:active R 2
 first:(swift d R V).Small (fun _=>1) (3*b-5)
 second:(swift d R V).Small Fin.val 3
 regular:∀x:Coord→E,eval x H=0→eval x (pd 3 H)≠0→eval x (pd 3 (pd 3 H))≠0→eval x R≠0
 contact:H∣pd 3 H*V+R*dr d 1 (after 3) H
theorem end_formula (d:Derivation ℤ E E) (P:MvPolynomial Coord E):
  dr d 1 (after 3) P=pathD d P+TT*pd 2 P:=by
 simp only[pathD,dr_apply,next_after (i:=2) (a:=3) Dp]
 simp[add_mul,Finset.sum_add_distrib,ite_mul]
<;>ring
theorem rapid_contact (hp:Banner.principal φ H) (hH:φ (pd 3 H)≠0)
  (hf:Flow φ d₀ D₀) (hv:φ V₂=φ R*D₀ (φ TT)):
  H∣pd 3 H*V₂+R*dr d₀ 1 (after 3) H:=by
 apply(hp _).mp
 have he:φ H=0:=(hp _).mpr dvd_rfl
 have hh:=hf.chain H
 rw[he,map_zero] at hh
 rw[map_add,map_mul,map_mul,hv,end_formula,map_add,map_mul]
 linear_combination -φ R*hh
theorem rapid_nonzero [CharP E 2130706433]
  (he:Δ=P*(R*Q)) (h:Δ=(pd 3 H)^2-pd 3 (pd 3 H)*(H+H))
  (x:Coord→E) (h₁:eval x H=0) (h₂:eval x (pd 3 H)≠0)
  (h₃:eval x (pd 3 (pd 3 H))≠0):
  eval x (2*pd 3 (pd 3 H)*(P*R))≠0:=by
 have hv:=congrArg (eval x) (h.symm.trans he)
 rw[map_sub,map_pow,map_mul,map_add,h₁,add_zero,mul_zero,sub_zero,
  ←mul_assoc P,map_mul] at hv
 have hn:=left_ne_zero_of_mul (show eval x (P*R)*eval x Q≠0 from hv ▸ pow_ne_zero 2 h₂)
 have htwo:(2:E)≠0:=by
  simpa only[Nat.cast_ofNat] using (show(↑(2:ℕ):E)≠0 by
   rw[Ne,CharP.cast_eq_zero_iff E 2130706433];decide)
 rw[map_mul,map_mul,map_ofNat];exact mul_ne_zero (mul_ne_zero htwo h₃) hn
theorem weighed_singleton (P:MvPolynomial Coord E):
  P.weightedTotalDegree (fun _=>1)=P.totalDegree:=by
 apply le_antisymm
 · exact Finset.sup_le_iff.mpr (WeightCap.of_total le_rfl)
 exact total_of_cap (Finset.sup_le_iff.mp le_rfl)
theorem Flow.rapid [CharP Φ 2130706433] [CharP E 2130706433]
  (hp:Banner.principal φ H) (hφ:Fractions φ.toRingHom) (hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2) (ha₀:pd 3 (pd 3 H)≠0)
  (hf:Flow φ d₀ D₀) (hz:D₀ z=0) (ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (hw:WeightCap Fin.val 6 H) (hb:H.totalDegree≤b) (hbl:8≤b) (hbh:b≤17):
  ∃R V,Rapid d₀ H b R V:=by
 let G:=pd 3 H
 let A:=pd 3 G
 let B:=middle H
 let C₀:=rootPart H
 let Δ:=B^2-A*C₀
 have he:Δ=G^2-A*(H+H):=by
  unfold Δ B A G C₀ rootPart middle
  ring
 have hh:φ H=0:=(hp _).mpr dvd_rfl
 have he':φ G^2=φ Δ:=by rw[he,map_sub,map_pow,map_mul,map_add,hh];ring
 have hg:G.degreeOf 3=1:=by
  have hl:=degree_if_partial ha₀
  have hu:=degreeOf_pderiv_le_sub_one 3 H
  unfold G;omega
 have hh':G=A*TT+B:=by unfold B A G middle;ring
 obtain⟨hA,hB,hC⟩:=quad_active hw (hb.trans (by omega))
 have hAn:φ A≠0:=low_ne hp hH (hA.weaken Dp) ha₀
 have hΔ:active Δ 2:=by
  rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
  exact kept_iff.mp ((kept_iff.mpr (mult_active hB hB)).sub
   (kept_iff.mpr (mult_active (hA.weaken Dp) hC)))
 have hn:Δ≠0:=fun h=>pow_ne_zero 2 hH (he'.trans (by rw[h,map_zero]))
 obtain⟨ha,hb',hc⟩:=quad_ranges hw Dp
 have hc':WeightCap Fin.val 6 Δ:=by
  rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
  exact(hb'.mul hb').sub (ha.mul hc)
 obtain⟨R,P,Q,U,V,hr,hf₁,hdq,hwp,hu,hv⟩:=hf.quotients hp hφ hH hd hg hH hz ht hs hA hAn hB
  (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' rfl
 let L:=2*A*(P*R)
 let F:=numerator d₀ A B R P U V
 have hΔ₀:Δ=P*R*Q:=by rw[hf₁,mul_assoc]
 have hn':P*R*Q≠0:=hΔ₀ ▸ hn
 have hn₁:=left_ne_zero_of_mul hn'
 have hn₂:=right_ne_zero_of_mul hn'
 have hl:active (P*R) 2:=(low_factor (by rwa[←hΔ₀]) hn').1
 have hL:active L 2:=mult_active (mult_active
  (kept_iff.mp (by simpa only[map_ofNat] using WeightCap.const (w:=mask (2:Coord)) (2:E)))
  (hA.weaken Dp)) hl
 have hdeg:1≤Δ.degreeOf 2:=by rw[hΔ₀,degreeOf_mul_eq hn₁ hn₂];omega
 have hV:φ F=φ L*D₀ (φ TT):=hf.velocity hA hAn hB hΔ he' hh' hH rfl hf₁ hu hv
 refine⟨L,F,hL,?_,?_,rapid_nonzero hf₁ he,rapid_contact hp hH hf hV⟩
 · obtain⟨ha₁,hb₁,hc₁⟩:=quad_ranges (WeightCap.of_total hb) (show 2*1≤b by omega)
   have h₀:Δ.totalDegree≤2*b-2:=by
    apply total_of_cap
    rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
    exact((hb₁.mul hb₁).mono (by change b-1+(b-1)≤_;clear * - hbl hbh; omega)).sub
     ((ha₁.mul hc₁).mono (by change b-2*1+b≤_;clear * - hbl hbh; omega))
   have hpr:(P*R).totalDegree≤2*b-3:=by
    rw[hΔ₀,totalDegree_mul_of_isDomain hn₁ hn₂] at h₀
    have hh:=degreeOf_le_totalDegree Q 2
    clear * - hbl hbh hdq h₀ hh; omega
   exact fast_size hf₁ hn hu hv ha₁ hb₁ hc₁ (WeightCap.of_total hpr)
    (by change 2*1≤b;omega) (by decide:1+0=1)
    (by change 2*b-3+(b-2*1)+0≤_;omega) (by change 1≤_;clear * - hbl hbh; omega)
    (by rw[weighed_singleton];exact hdeg.trans (degreeOf_le_totalDegree Δ 2)) (after_one 3)
 have hwr:R.weightedTotalDegree Fin.val=0:=by
  obtain⟨D,hD⟩:=hr
  have hh:=univariate_degree hA
  change A.weightedTotalDegree _=0 at hh
  have hnA:A≠0:=ha₀
  change A=R*D at hD
  rw[hD] at hh hnA
  rw[weightedTotalDegree_mul _ _ _ (left_ne_zero_of_mul hnA) (right_ne_zero_of_mul hnA)] at hh
  omega
 have hpr:WeightCap Fin.val 2 (P*R):=
  (show WeightCap Fin.val 2 P from Finset.sup_le_iff.mp hwp).mul
   (show WeightCap Fin.val 0 R from Finset.sup_le_iff.mp hwr.le)
 exact fast_size hf₁ hn hu hv ha hb' hc hpr Dp (by decide:(2:Coord).val+1=(3:Coord).val)
  Dp Dp (by have:=val_bound Δ;change 2≤_;clear * - hdeg this; omega) (after_index 3)
end Aster71.Plane
end
end
section
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{K:Type} [Field K][Algebra K Φ]
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{G A₀ P₀ Q₀ Δ W:MvPolynomial Coord E}
open GCDMonoid
variable{A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁:MvPolynomial Coord E}
variable{D₁ L L':Derivation ℤ Φ Φ}
variable{G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀:Φ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
local notation "SS" => (MvPolynomial.X 2 : MvPolynomial Coord E)
local notation "pd" => MvPolynomial.pderiv
variable{R:MvPolynomial Coord E}
variable{U₂ V₂ J₂:MvPolynomial Coord E}
namespace ClearRate
variable{F G₀ X₀ Y₀:MvPolynomial Coord E}
theorem square_cut(hf:Prime F)(h:F^i∣P^2):F^((i+1)/2)∣P:=by
 by_cases hp:P=0
 · rw[hp];exact dvd_zero _
 have hu:=(FiniteMultiplicity.of_prime_left hf (pow_ne_zero 2 hp)).pow_dvd_iff_le_multiplicity.mp h
 rw[multiplicity_pow hf] at hu
 exact pow_dvd_of_le_multiplicity (by clear * - hu; omega)
theorem product(h:F^i∣P)(h':F^j∣Q)(hl:k≤ i+j):F^k∣P*Q:=by
 apply dvd_trans (pow_dvd_pow F hl)
 rw[pow_add]
 exact mul_dvd_mul h h'
theorem drop(h:F^i∣P)(D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)):
  F^(i-1)∣D P:=by
 obtain⟨Q,rfl⟩:=h
 rw[D.leibniz,smul_eq_mul,smul_eq_mul,D.leibniz_pow,smul_eq_mul,nsmul_eq_mul]
 exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
  (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right ..) _) _)
theorem keep(h:F^i∣P)(he:pd 2 F=0):F^i∣pd 2 P:=by
 obtain⟨Q,rfl⟩:=h
 rw[pderiv_mul,Derivation.leibniz_pow,he]
 simp
theorem clear(ha:A₀≠0)(ha':active A₀ 0)(hΔ:Δ≠0)
  (he:Δ=B₁^2-A₀*C₁)(hs:A₀∣(pd 2 B₁)^2)
  (hrel:Δ*Y₀=pd 2 Δ*X₀)
  (hc:X₀=pathD d₀ Δ*(A₀*TT+B₁)-pd 2 Δ*(B₁*TT+C₁)-2*Δ*headRise d₀ A₀ B₁):
  A₀∣Y₀:=by
 by_cases hy:Y₀=0
 · rw[hy];exact dvd_zero _
 apply(UniqueFactorizationMonoid.dvd_iff_multiplicity_le ha hy).mpr
 intro F hf
 let a:=multiplicity F A₀
 let m:=multiplicity F Δ
 have ha₀:F^a∣A₀:=pow_dvd_of_le_multiplicity le_rfl
 have hm₀:F^m∣Δ:=pow_dvd_of_le_multiplicity le_rfl
 by_cases hz:0<a
 case neg=>change a≤_;omega
 have hfa:F∣A₀:=(dvd_pow_self _ (by omega:a≠0)).trans ha₀
 have hf₂:pd 2 F=0:=by
  obtain⟨V,hV⟩:=hfa
  have hh:=low_two (ha'.weaken (by decide))
  rw[hV,degreeOf_mul_eq hf.ne_zero (right_ne_zero_of_mul (by rwa[←hV]:F*V≠0))] at hh
  exact pderiv_eq_zero_of_degreeOf_eq_zero (by omega)
 have heA:=ha'.silent (show(0:Coord)<2 by decide)
 have he':pd 2 Δ=2*B₁*pd 2 B₁-A₀*pd 2 C₁:=by
  rw[he,map_sub,pderiv_mul,Derivation.leibniz_pow,heA]
  simp[smul_eq_mul,mul_assoc]
 have hp:=square_cut hf (ha₀.trans hs)
 have hB:F^((min m a+1)/2)∣B₁:=by
  apply square_cut hf
  rw[show B₁^2=Δ+A₀*C₁ by rw[he];ring]
  exact dvd_add ((pow_dvd_pow _ (min_le_left ..)).trans hm₀)
   (dvd_mul_of_dvd_left ((pow_dvd_pow _ (min_le_right ..)).trans ha₀) _)
 have hv:F^(m+a)∣pd 2 Δ*X₀:=by
  by_cases h:a≤m
  · have h₀:F^a∣Δ:=(pow_dvd_pow _ h).trans hm₀
    have h₁:F^1∣A₀*TT+B₁:=
     dvd_add (dvd_mul_of_dvd_left ((pow_dvd_pow _ hz).trans ha₀) _)
      ((pow_dvd_pow _ (by omega)).trans hB)
    have hd:F^a∣X₀:=by
     rw[hc]
     exact dvd_sub (dvd_sub (product (drop h₀ _) h₁ (by omega))
      (dvd_mul_of_dvd_left (keep h₀ hf₂) _))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h₀ _) _)
    exact product (keep hm₀ hf₂) hd le_rfl
  have hd:F^((m+a+1)/2)∣pd 2 Δ:=by
   rw[he']
   exact dvd_sub (product (dvd_mul_of_dvd_right hB _) hp (by clear * - h; omega))
    (dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega)).trans ha₀) _)
  have hX:X₀=A₀*(2*pathD d₀ B₁*(B₁*TT+C₁)-pathD d₀ C₁*(A₀*TT+B₁)
    + pd 2 C₁*(B₁*TT+C₁)+(pathD d₀ A₀+2*pd 2 B₁)*(C₁*TT)) -
    (pathD d₀ A₀+2*pd 2 B₁)*B₁*(C₁+2*B₁*TT):=by
   rw[hc,he',he,map_sub,Derivation.leibniz_pow,Derivation.leibniz]
   simp only[smul_eq_mul,nsmul_eq_mul,headRise]
   ring
  have hl:F^((m+a)/2)∣X₀:=by
   rw[hX]
   have hL:F^(a/2)∣pathD d₀ A₀+2*pd 2 B₁:=
    dvd_add ((pow_dvd_pow _ (by omega)).trans (drop ha₀ _))
     (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega)).trans hp) _)
   refine dvd_sub (dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega)).trans ha₀) _)
    (dvd_mul_of_dvd_left (product hL hB ?_) _)
   clear * - h; omega
  exact product hd hl (by clear * -; omega)
 rw[←hrel] at hv
 have hm:=FiniteMultiplicity.of_prime_left hf (mul_ne_zero hΔ hy)
 have heq:=hm.pow_dvd_iff_le_multiplicity.mp hv
 rw[multiplicity_mul hf hm] at heq
 change multiplicity F Δ+a≤ multiplicity F Δ+_ at heq
 exact Nat.le_of_add_le_add_left heq
end ClearRate
namespace ClearRate
variable[CharP E 2130706433]
theorem low_dvd(ha:active A₀ 0)(hn:A₀≠0)(hr:R∣A₀)(i:Coord)(hi:0< i):
  R.degreeOf i=0:=by
 obtain⟨V,hV⟩:=hr
 have hc:A₀.degreeOf i=0:=by
  by_contra he
  exact ha i (mem_vars_iff_degreeOf_ne_zero.mpr he) |>.not_gt hi
 rw[hV] at hn hc
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hc
 omega
theorem lead_square(ha:active A₀ 0)(hB:B₁.weightedTotalDegree Fin.val≤3)
  (he:Δ=B₁^2-A₀*C₁)(hl:Δ.degreeOf 2=1):
  A₀∣(pd 2 B₁)^2:=by
 have hA:=ha.silent (show(0:Coord)<2 by decide)
 have hc:pd 2 (pd 2 Δ)=0:=
  pderiv_eq_zero_of_degreeOf_eq_zero (by have:=degreeOf_pderiv_le_sub_one 2 Δ;omega)
 have hb:pd 2 (pd 2 B₁)=0:=
  pderiv_eq_zero_of_degreeOf_eq_zero (by
   have:=degreeOf_pderiv_le_sub_one 2 B₁;have:=val_bound B₁;omega)
 have h:(2:E)≠0:=by
  rw[show(2:E)=(2:ℕ) by norm_num,Ne,CharP.cast_eq_zero_iff E 2130706433];decide
 have hi:IsUnit (2:MvPolynomial Coord E):=by
  simpa only[map_ofNat] using (isUnit_iff_ne_zero.mpr h).map (C (σ:=Coord))
 apply hi.dvd_mul_left.mp
 rw[he,sq,map_sub,pderiv_mul,pderiv_mul,hA,zero_mul,zero_add,map_sub,
  map_add,pderiv_mul,pderiv_mul,pderiv_mul,hA,hb] at hc
 exact⟨pd 2 (pd 2 C₁),by linear_combination hc⟩
theorem large_companion[CharP E 2130706433](hP:Squarefree P)
  (hn:P*Q≠0)(hu:(P*Q).degreeOf 1≤4)
  (hd:P*Q∣(pderiv 1 (P*Q))^10):P.degreeOf 1≤Q.degreeOf 1:=by
 have hp:=left_ne_zero_of_mul hn
 have hq:=right_ne_zero_of_mul hn
 have hh:P∣pderiv 1 (P*Q):=
  (hP.dvd_pow_iff_dvd (by decide:10≠0)).mp ((dvd_mul_right ..).trans hd)
 rw[pderiv_mul] at hh
 have h:P∣Q*pderiv 1 P:=by
  simpa[mul_comm] using ((dvd_add_left (dvd_mul_right P (pderiv 1 Q))).mp
   (show P∣Q*pderiv 1 P+P*pderiv 1 Q by simpa[add_comm,mul_comm] using hh))
 rw[degreeOf_mul_eq hp hq] at hu
 obtain⟨j,hj,hj'⟩:=final_term hp (ι:=1) (by omega)
 let d:=(pderiv (R:=E) (σ:=Coord) 1).restrictScalars ℤ
 have he:P∣Q*(pderiv 1)^[j] P:=iterated_pole (D:=d) hP h j
 obtain⟨U,hU⟩:=he
 have hv:P*U≠0:=hU ▸ mul_ne_zero hq hj
 have hm:=congrArg (degreeOf (1:Coord)) hU
 rw[degreeOf_mul_eq hq hj,hj',degreeOf_mul_eq hp (right_ne_zero_of_mul hv)] at hm
 omega
theorem shorten(ha:active A₀ 0)(hn:A₀≠0)
  (hB:B₁.weightedTotalDegree Fin.val≤3)(he:Δ=B₁^2-A₀*C₁)
  (hr:R∣A₀)(hrel:Δ=P*(R*Q))(hΔ:Δ≠0)(hact:active Δ 2)(hw:Δ.weightedTotalDegree Fin.val≤6)
  (hP:Squarefree P)(hQ:0<Q.degreeOf 2)
  (hu:U₂*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ)
  (hv:Q*V₂=pathD d₀ Δ*B₁-pd 2 Δ*C₁)
  (hl:Δ.degreeOf 2=1)(hh:pd 2 Δ∣(pd 1 (pd 2 Δ))^10)
  (hL:2≤P.weightedTotalDegree Fin.val):
  ∃J K U:MvPolynomial Coord E,A₀=K*J ∧
   numerator d₀ A₀ B₁ R P U₂ V₂=K*U∧J.totalDegree+3≤Q.totalDegree ∧
   J.totalDegree+2≤(pd 2 Q).totalDegree∧pd 2 Δ=P*(R*pd 2 Q):=by
 have hPQ:P*(R*Q)≠0:=by rwa[←hrel]
 have hRQ:=right_ne_zero_of_mul hPQ
 have hR:=left_ne_zero_of_mul hRQ
 have h₂:R.degreeOf 2=0:=low_dvd ha hn hr _ (by decide)
 have h₂':P.degreeOf 2=0:=by
  rw[hrel,degreeOf_mul_eq (left_ne_zero_of_mul hPQ) hRQ,
   degreeOf_mul_eq hR (right_ne_zero_of_mul hRQ)] at hl
  omega
 have hp:=low_shorten (low_factor (by rwa[←hrel]:active (P*(R*Q)) 2) hPQ).1 h₂'
 have hlead:pd 2 Δ=P*(R*pd 2 Q):=by
  rw[hrel,pderiv_mul,pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero h₂',
   pderiv_eq_zero_of_degreeOf_eq_zero h₂,zero_mul,zero_add,zero_mul,zero_add]
 have hsize:(pd 2 Δ).degreeOf 1≤4:=by
  have hh₀:WeightCap Fin.val 6 Δ:=Finset.sup_le_iff.mp hw
  have hh₁:WeightCap Fin.val 4 (pd 2 Δ):=hh₀.pd 2
  simpa using (val_axis (pd 2 Δ) 1).trans
   (show(pd 2 Δ).weightedTotalDegree Fin.val≤4 from Finset.sup_le_iff.mpr hh₁)
 have hne:pd 2 Δ≠0:=partial_drop (by omega) (by omega)
 let N:=numerator d₀ A₀ B₁ R P U₂ V₂
 have hadd:A₀∣pd 2 Q*N:=by
  apply clear hn ha hΔ he (lead_square ha hB he hl) _ (numerator_formula hrel hu hv)
  rw[hlead,hrel];unfold N;ring
 obtain⟨J,K,V,hA,hJ,hco⟩:=peel A₀ (pd 2 Q)
 have hk:K∣N:=by
  rw[hA,hJ,mul_assoc] at hadd
  rw[hA] at hn
  exact hco.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left (left_ne_zero_of_mul hn)).mp hadd)
 obtain⟨U,hU⟩:=hk
 refine⟨J,K,U,(hA.trans (mul_comm ..)),hU,?_⟩
 rw[hlead] at hne hsize hh
 have hlarge:=large_companion hP hne hsize hh
 have hlead':=right_ne_zero_of_mul hne
 have hnot:=right_ne_zero_of_mul hlead'
 have hnot':J*V≠0:=by rwa[←hJ]
 have hsmall:J.degreeOf 1=0:=low_dvd ha hn ⟨K,hA⟩ _ (by decide)
 have hsmall':R.degreeOf 1=0:=low_dvd ha hn hr _ (by decide)
 have hval:=affine_weight hp
 rw[degreeOf_mul_eq hR hnot,hsmall',hJ,degreeOf_mul_eq (left_ne_zero_of_mul hnot') (right_ne_zero_of_mul hnot'),hsmall] at hlarge
 have hV:=degreeOf_le_totalDegree V 1
 have hstep:(pd 2 Q).totalDegree+1≤Q.totalDegree:=by
  obtain⟨x,hx,he⟩:=(pd 2 Q).support.exists_mem_eq_sup (support_nonempty.mpr hnot) Finsupp.degree
  have hy:=mem_support_iff.mp hx
  rw[coeff_pderiv] at hy
  have hz:=le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hy))
  change Finsupp.degree (x+Finsupp.single (2:Coord) 1)≤Q.totalDegree at hz
  rw[map_add Finsupp.degree,Finsupp.degree_single] at hz
  exact(Nat.add_le_add_right he.le 1).trans hz
 have hQ':0<Q.totalDegree:=hQ.trans_le (degreeOf_le_totalDegree Q 2)
 rw[hJ,totalDegree_mul_of_isDomain (left_ne_zero_of_mul hnot') (right_ne_zero_of_mul hnot')] at hstep
 refine⟨by clear * - hL hlarge hval hV hstep; omega,?_,hlead⟩
 rw[hJ,totalDegree_mul_of_isDomain (left_ne_zero_of_mul hnot') (right_ne_zero_of_mul hnot')];clear * - hL hlarge hval hV; omega
end ClearRate
theorem Flow.priced_quotients[CharP Φ 2130706433][CharP E 2130706433]
  (hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)(hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2)(hg:G.degreeOf 3=1)(hg':φ G≠0)
  (hf:Flow φ d₀ D₀)(hz:D₀ z=0)(ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (ha:active A₀ 0)(ha':φ A₀≠0)
  (hb:active B₁ 2)(hb':B₁.weightedTotalDegree Fin.val≤3)
  (hΔ:active Δ 2)(hw:Δ.weightedTotalDegree Fin.val≤6)
  (h₁:(φ G)^2=φ Δ)(h₂:G=A₀*TT+B₁)
  (h₃:Δ=B₁^2-A₀*C₁):
  ∃R P Q U V:MvPolynomial Coord E,R∣A₀∧Δ=P*(R*Q) ∧
   0<Q.degreeOf 2∧P.weightedTotalDegree Fin.val≤2∧Squarefree P ∧
   P.degreeOf 2<(R*Q).degreeOf 2 ∧
   U*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ∧Q*V=pathD d₀ Δ*B₁-pd 2 Δ*C₁:=by
 obtain⟨W,hW,hnW,hsq⟩:=hf.clear_transport hp hφ hH hz ht hs ha hb hΔ hg' h₁ h₂
 have h₀:A₀≠0:=fun h=>ha' (by rw[h,map_zero])
 have hn:Δ≠0:=fun h=>pow_ne_zero 2 hg' (h₁.trans (by rw[h,map_zero]))
 obtain⟨R,P,Q,U,V,hr,hrel,he,hdiv,hu,hv⟩:=
  common_sheet (B₁:=B₁) (C₁:=C₁) (W:=W) (F₁:=pd 2 Δ) (L₁:=pathD d₀ Δ) h₀
   (by rwa[←h₃]) (by rwa[←h₃])
 rw[←h₃] at he
 have htop:P.degreeOf 2<(R*Q).degreeOf 2:=hf.half hp hφ hH hz ht hs hg'
  (by rwa[he]) hW hnW (h₁.trans (congrArg φ he.symm)) (quadratic_out hp hd hg) hdiv
 have hn':P*(R*Q)≠0:=he.symm ▸ hn
 have hrq:=right_ne_zero_of_mul hn'
 have hu':U*(R*Q)=transportD d₀ A₀ B₁ (P*(R*Q)):=by rw[he,transportD_apply,hu]
 have hs':=radical_velocity (left_ne_zero_of_mul hn') hrq hrel hu'
 have hw':=hf.slope_price hp hφ hH hd hg hz ht hs ha ha' hb hb' hΔ hw h₁ h₂ he.symm hn htop hs'
 refine⟨R,P,Q,U,V,hr,he.symm,?_,hw',hs',htop,hu,hv⟩
 have hz':R.degreeOf 2=0:=by
  obtain⟨T,hT⟩:=hr
  have hh:=low_two (ha.weaken (by decide))
  rw[hT] at hh h₀
  rw[degreeOf_mul_eq (left_ne_zero_of_mul h₀) (right_ne_zero_of_mul h₀)] at hh
  omega
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hrq) (right_ne_zero_of_mul hrq),hz'] at htop
 omega
end Aster71.Plane
end
end
section
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{K:Type} [Field K][Algebra K Φ]
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{G A₀ P₀ Q₀ Δ W:MvPolynomial Coord E}
open GCDMonoid
variable{A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁:MvPolynomial Coord E}
variable{D₁ L L':Derivation ℤ Φ Φ}
variable{G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀:Φ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
local notation "SS" => (MvPolynomial.X 2 : MvPolynomial Coord E)
local notation "pd" => MvPolynomial.pderiv
variable{R:MvPolynomial Coord E}
variable{U₂ V₂ J₂:MvPolynomial Coord E}
namespace Conic
def oddSteps(j:ℕ):ℕ→ℤ
 | 0=>1
 | n+1=>(2*j+1-2*n)*oddSteps j n
theorem square_rate(h:Evaluates φ δ)(hp:active P 2)
  (hy:2*φ P *δ y= (2*j+1)*δ (φ P)*y)(n:ℕ):
  ∃R:MvPolynomial Coord E,active R 2 ∧
   (2*φ P)^n*δ^[n] y=φ R*y ∧
   P∣R-C (oddSteps j n:E)*(pderiv 1 P)^n:=by
 induction n with
 | zero=>exact⟨1,kept_iff.mp WeightCap.one,by simp,by simp[oddSteps]⟩
 | succ n ih=>
  obtain⟨R,hr,he,hdiv⟩:=ih
  let B:=C (2*j+1-2*(n:E))*pderiv 1 P
  refine⟨B*R+C 2*P*pderiv 1 R,?_,?_,?_⟩
  · have hB:active B 2:=mult_active (kept_iff.mp (WeightCap.const _)) (low_partial hp 1)
    exact kept_iff.mp ((kept_iff.mpr (mult_active hB hr)).add (kept_iff.mpr
     (mult_active (mult_active (kept_iff.mp (WeightCap.const _)) hp) (low_partial hr 1))))
  · have h₀:(2*φ P)*δ ((2*φ P)^n)=n*(2*φ P)^n*(2*δ (φ P)):=by
     cases n with
     | zero=>simp
     | succ k=>
      rw[δ.leibniz_pow,smul_eq_mul,nsmul_eq_mul,Nat.succ_sub_one,δ.leibniz,smul_eq_mul,smul_eq_mul]
      simp only[show δ 2=0 by rw[show(2:Φ)=1+1 by norm_num,map_add];simp,mul_zero,add_zero]
      rw[pow_succ];ring
    have hh:=congrArg δ he
    rw[δ.leibniz,δ.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,h _ hr] at hh
    rw[Function.iterate_succ_apply',pow_succ,map_add,map_mul φ B R,
     show φ B=(2*j+1-2*(n:Φ))*δ (φ P) by
      unfold B
      rw[map_mul,h _ hp,←algebraMap_eq,φ.commutes];simp[map_ofNat]]
    rw[map_mul φ (C 2*P),map_mul φ (C 2),show φ (C 2)=2 by rw[←algebraMap_eq,φ.commutes];simp[map_ofNat]]
    linear_combination 2*φ P*hh-δ^[n] y*h₀-n*(2*δ (φ P))*he+φ R*hy
  · have he':B*R+C 2*P*pderiv 1 R-C (oddSteps j (n+1):E)*(pderiv 1 P)^(n+1) =
      B*(R-C (oddSteps j n:E)*(pderiv 1 P)^n)+C 2*P*pderiv 1 R:=by
     unfold B
     rw[oddSteps,Int.cast_mul,map_mul,pow_succ]
     push_cast
     ring
    rw[he']
    exact dvd_add (dvd_mul_of_dvd_right hdiv _) (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
theorem power_constraint(hj:j≤11)[CharP E 2130706433]
  (hp:Banner.principal φ H)(hH:φ (pderiv 3 H)≠0)(h:Evaluates φ δ)
  (hu:active P 2)(hy:2*φ P *δ y= (2*j+1)*δ (φ P)*y)(hn:y≠0)(hd:Drops δ 23 y):
  P∣(pderiv 1 P)^24:=by
 obtain⟨R,hr,he,hdiv⟩:=square_rate h hu hy 24
 have hh:φ R=0:=by
  have hz:δ^[24] y=0:=hd
  rw[hz,mul_zero] at he
  exact(mul_eq_zero.mp he.symm).resolve_right hn
 have hc:(oddSteps j 24:E)≠0:=by
  rw[Ne,CharP.intCast_eq_zero_iff E 2130706433]
  interval_cases j<;>decide
 have hi:IsUnit (C (oddSteps j 24:E):MvPolynomial Coord E):=(isUnit_iff_ne_zero.mpr hc).map C
 have he':R=0:=by by_contra hf;exact low_ne hp hH hr hf hh
 rw[he',zero_sub,dvd_neg] at hdiv
 exact hi.dvd_mul_left.mp hdiv
variable{r₁:Φ}
def shift(δ:Derivation ℤ Φ Φ)(c:Φ):Φ →+ Φ where
 toFun:=fun x=>δ x-c*x
 map_zero':=by simp
 map_add' x y:=by rw[map_add];ring
theorem shift_apply(δ:Derivation ℤ Φ Φ)(c x:Φ):shift δ c x=δ x-c*x:=rfl
def Dies(δ:Derivation ℤ Φ Φ)(c:Φ)(n:ℕ)(x:Φ):=(shift δ c)^[n+1] x=0
namespace Dies
theorem zero(δ:Derivation ℤ Φ Φ)(c:Φ)(n:ℕ):Dies δ c n 0:=by
 induction n with
 | zero=>exact map_zero (shift δ c)
 | succ n ih=>unfold Dies at *;rw[Function.iterate_succ_apply',ih,map_zero]
theorem step:Dies δ r₁ (n+1) x↔Dies δ r₁ n (shift δ r₁ x):=
 by unfold Dies;rw[Function.iterate_succ_apply]
theorem add(h:Dies δ r₁ n x)(h':Dies δ r₁ n y):Dies δ r₁ n (x+y):=by
 induction n generalizing x y with
 | zero=>exact(map_add (shift δ r₁) x y).trans (by rw[show shift δ r₁ x=0 from h,show shift δ r₁ y=0 from h',zero_add])
 | succ n ih=>
  rw[step,map_add]
  exact ih (step.mp h) (step.mp h')
theorem sub(h:Dies δ r₁ n x)(h':Dies δ r₁ n y):Dies δ r₁ n (x-y):=by
 induction n generalizing x y with
 | zero=>exact(map_sub (shift δ r₁) x y).trans (by rw[show shift δ r₁ x=0 from h,show shift δ r₁ y=0 from h',sub_zero])
 | succ n ih=>
  rw[step,map_sub]
  exact ih (step.mp h) (step.mp h')
theorem mul{n m:ℕ}{x y:Φ}(h:Dies δ r₁ n x)(h':Drops δ m y):Dies δ r₁ (n+m) (x*y):=by
 have he (x y:Φ):shift δ r₁ (x*y)=x*δ y+y*shift δ r₁ x:=by
  rw[shift_apply,shift_apply,δ.leibniz,smul_eq_mul,smul_eq_mul];ring
 cases n with
 | zero=>
  rw[zero_add]
  have hx:shift δ r₁ x=0:=h
  induction m generalizing y with
  | zero=>
   change shift δ r₁ (x*y)=0
   rw[he,hx,show δ y=0 from h',mul_zero,mul_zero,add_zero]
  | succ m ih=>
   rw[step,he,hx,mul_zero,add_zero]
   exact ih (Drops.step.mp h')
 | succ n=>
  rw[Nat.succ_add,step,he,mul_comm y]
  refine add ?_ (mul (step.mp h) h')
  cases m with
  | zero=>rw[show δ y=0 from h',mul_zero];exact zero ..
  | succ m=>
   rw[show n+(m+1)=n+1+m by omega]
   exact mul h (Drops.step.mp h')
termination_by n+m
decreasing_by all_goals omega
end Dies
theorem force[CharP E 2130706433]
  (hp:Banner.principal φ H)(hH:φ (pd 3 H)≠0)(h:Evaluates φ δ)
  (hu:active P 2)(ha:Drops δ 2 (φ P))
  (he:(2*φ P)*r₁=δ (φ P))(hy:y≠0)
  (hd:Drops δ 12 y)(ht:Dies δ r₁ 11 y):
  P∣(pd 1 P)^24:=by
 let f:=shift δ r₁
 let F (i:ℕ):=(2*φ P)^i*f^[i] y
 have hr (i:ℕ):F (i+1)=2*φ P*δ (F i)-(2*i+1)*δ (φ P)*F i:=by
  have h₀:(2*φ P)*δ ((2*φ P)^i)=i*(2*φ P)^i*(2*δ (φ P)):=by
   cases i with
   | zero=>simp
   | succ k=>
    rw[δ.leibniz_pow,smul_eq_mul,nsmul_eq_mul,Nat.succ_sub_one,δ.leibniz,smul_eq_mul,smul_eq_mul]
    simp only[show δ 2=0 by rw[show(2:Φ)=1+1 by norm_num,map_add];simp,mul_zero,add_zero]
    rw[pow_succ];ring
  unfold F
  rw[Function.iterate_succ_apply',show f (f^[i] y)=δ (f^[i] y)-r₁*f^[i] y from rfl,
   δ.leibniz,smul_eq_mul,smul_eq_mul,pow_succ]
  linear_combination -(2*φ P)^i*f^[i] y*he-f^[i] y*h₀
 have hfd (i:ℕ):Drops δ (12+i) (F i):=by
  induction i with
  | zero=>simpa[F] using hd
  | succ i ih=>
   rw[hr]
   have h₂:Drops δ 0 (2:Φ):=by change δ 2=0;rw[show(2:Φ)=1+1 by norm_num,map_add];simp
   have hi:Drops δ 0 (2*i+1:Φ):=by
    change δ (2*(i:Φ)+1)=0
    rw[show(2*(i:Φ)+1)=((2*i+1:ℕ):Φ) by push_cast;rfl];simp[show δ 2=0 from h₂]
   have hj:Drops δ (11+i) (δ (F i)):=
    Drops.step.mp (by simpa only[show 11+i+1=12+i by omega] using ih)
   rw[show 12+i.succ=2+(11+i) by omega]
   refine Drops.sub ((h₂.left ha).mul hj) ?_
   rw[show 2+(11+i)=1+(12+i) by omega]
   exact(hi.left (Drops.step.mp ha)).mul ih
 have hall (i:ℕ) (hi:i≤12):F i≠0∨P∣(pd 1 P)^24:=by
  induction i with
  | zero=>left;simpa[F] using hy
  | succ i ih=>
   rcases ih (by omega) with hn|hn
   · by_cases hf:F (i+1)=0
     · rw[hr,sub_eq_zero] at hf
       exact Or.inr (power_constraint (j:=i) (by omega) hp hH h hu hf hn ((hfd i).up (by omega)))
     exact Or.inl hf
   exact Or.inr hn
 have hf:F 12=0:=by unfold F;rw[show f^[12] y=0 from ht,mul_zero]
 exact(hall 12 le_rfl).resolve_left (not_not.mpr hf)
namespace Dies
theorem twisted{n m:ℕ}{x y:Φ}(h:Dies δ r₁ n x)(h':Dies δ r₁ m y):
  Dies δ (r₁+r₁) (n+m) (x*y):=by
 have he (x y:Φ):shift δ (r₁+r₁) (x*y)=x*shift δ r₁ y+y*shift δ r₁ x:=by
  rw[shift_apply,shift_apply,shift_apply,δ.leibniz,smul_eq_mul,smul_eq_mul];ring
 cases n with
 | zero=>
  rw[zero_add]
  have hx:shift δ r₁ x=0:=h
  induction m generalizing y with
  | zero=>
   change shift δ (r₁+r₁) (x*y)=0
   rw[he,hx,show shift δ r₁ y=0 from h',mul_zero,mul_zero,add_zero]
  | succ m ih=>
   rw[step,he,hx,mul_zero,add_zero]
   exact ih (step.mp h')
 | succ n=>
  rw[Nat.succ_add,step,he,mul_comm y]
  refine add ?_ (twisted (step.mp h) h')
  cases m with
  | zero=>rw[show shift δ r₁ y=0 from h',mul_zero];exact zero ..
  | succ m=>
   rw[show n+(m+1)=n+1+m by omega]
   exact twisted h (step.mp h')
termination_by n+m
decreasing_by all_goals omega
theorem plain{A:Φ}(h:Dies δ r₁ n x)(ha:A≠0)(hd:δ A=r₁*A):
  Drops δ n (x/A):=by
 have he (x:Φ):δ (x/A)=shift δ r₁ x/A:=by
  rw[δ.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,hd,shift_apply]
  field_simp
 induction n generalizing x with
 | zero=>
  change δ (x/A)=0
  rw[he,show shift δ r₁ x=0 from h,zero_div]
 | succ n ih=>
  rw[Drops.step,he]
  exact ih (step.mp h)
theorem pair{A:Φ}(h:Dies δ r₁ n x)(h':Dies δ r₁ n y)
  (ha:A≠0)(hd:2*A*r₁=δ A)(hl:Drops δ 2 A):
  Drops δ (n+n+2) (x*y):=by
 have hh:=((h.twisted h').plain ha (by rw[←hd];ring)).mul hl
 rwa[div_mul_cancel₀ _ ha] at hh
end Dies
theorem sum_drops{I:Type}(s:Finset I)(f:I→Φ)
  (h:∀i,Drops δ n (f i)):Drops δ n (∑i∈s,f i):=by
 induction s using Finset.induction_on with
 | empty=>rw[Finset.sum_empty];exact Drops.zero ..
 | insert i s hi ih=>rw[Finset.sum_insert hi];exact(h i).add ih
end Conic
end Aster71.Plane
end
noncomputable section
namespace Aster71.Plane.Conic
set_option backward.isDefEq.respectTransparency false
open Polynomial
open scoped Classical
variable{K Φ:Type} [Field K][Field Φ][Algebra K Φ]
variable{z x y:Φ}{D:Derivation ℤ Φ Φ}
variable{P Q F G U V:Polynomial K}
variable{a b c d k r:K}{e M:Derivation ℤ K K}
variable{n:ℕ}
local notation "ι" => algebraMap K Φ
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
theorem degree_coeffDer(e:Derivation ℤ K K)(P:Polynomial K):
  (coeffDer e P).natDegree≤P.natDegree:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro i hi
 rw[coeffDer_coeff,coeff_eq_zero_of_natDegree_lt hi,map_zero]
theorem commute(he:coeffDer e Q=0)(h:Q∣P):Q∣coeffDer e P:=by
 obtain⟨U,rfl⟩:=h
 rw[Derivation.leibniz,he,smul_zero,add_zero,smul_eq_mul]
 exact dvd_mul_right ..
theorem constant_coprime(Q:Polynomial K)(ha:a≠0):IsCoprime Q (C a):=
 ⟨0,C a⁻¹,by rw[zero_mul,zero_add,←map_mul,inv_mul_cancel₀ ha,map_one]⟩
def vary(e:Derivation ℤ K K)(r:K)(P:Polynomial K):=
 coeffDer e P-C r*P
theorem vary_coeff(e:Derivation ℤ K K)(r:K)(P:Polynomial K)(i:ℕ):
  (vary e r P).coeff i=shift e r (P.coeff i):=by
 rw[vary,coeff_sub,coeffDer_coeff,coeff_C_mul];rfl
theorem vary_bound(e:Derivation ℤ K K)(r:K)(P:Polynomial K):
  (vary e r P).natDegree≤P.natDegree:=
 (natDegree_sub_le ..).trans (max_le (degree_coeffDer e P) (natDegree_C_mul_le r P))
theorem tangent(he:coeffDer e Q=0)(hc:IsCoprime Q P)
  (ha:a≠0)(h₂:(2:K)≠0)(hr:2*a*r=e a)
  (hs:Q∣G^2-C a*P^2):
  Q∣P*vary e r G-G*coeffDer e P:=by
 have hc':IsCoprime Q (G^2):=by
  obtain⟨f,hf⟩:=hs
  rw[sub_eq_iff_eq_add.mp hf,add_comm,mul_comm Q]
  exact((constant_coprime Q ha).mul_right hc.pow_right).add_mul_right_right f
 have hd:=commute he hs
 rw[sq,sq,map_sub,Derivation.leibniz,Derivation.leibniz,Derivation.leibniz,coeffDer_C,←hr] at hd
 simp only[smul_eq_mul,map_mul,map_ofNat] at hd
 apply((constant_coprime Q h₂).mul_right ((IsCoprime.pow_right_iff (by decide:0<2)).mp hc')).dvd_of_dvd_mul_left
 rw[map_ofNat]
 convert dvd_sub (dvd_mul_of_dvd_right hd P)
  (dvd_mul_of_dvd_right hs (2*(coeffDer e P+C r*P))) using 1
 unfold vary
 ring
theorem next(he:coeffDer e Q=0)(hc:IsCoprime Q P)
  (ht:Q∣P*vary e r G-G*coeffDer e P)
  (h:Q∣P*U-G*V):Q∣P*vary e r U-G*coeffDer e V:=by
 have hd:=commute he h
 rw[map_sub,Derivation.leibniz,Derivation.leibniz] at hd
 simp only[smul_eq_mul] at hd
 apply hc.dvd_of_dvd_mul_left
 convert dvd_add (dvd_sub (dvd_mul_of_dvd_right hd P)
  (dvd_mul_of_dvd_right h (coeffDer e P+C r*P))) (dvd_mul_of_dvd_left ht V) using 1
 unfold vary
 ring
theorem vanish(he:coeffDer e Q=0)(hc:IsCoprime Q P)
  (ht:Q∣P*vary e r G-G*coeffDer e P)
  (h:Q∣P*U-G*V)(hu:U.natDegree<Q.natDegree)
  (hv:∀i,Drops e n (V.coeff i)):∀i,Dies e r n (U.coeff i):=by
 induction n generalizing U V with
 | zero=>
  have hz:coeffDer e V=0:=by
   ext i
   exact hv i
  have hh:=next he hc ht h
  rw[hz,mul_zero,sub_zero] at hh
  have hn:=eq_zero_of_dvd_of_natDegree_lt (hc.dvd_of_dvd_mul_left hh)
   ((vary_bound ..).trans_lt hu)
  intro i
  change shift e r _=0
  rw[←vary_coeff,hn,coeff_zero]
 | succ n ih=>
  intro i
  rw[Dies.step,←vary_coeff]
  exact ih (next he hc ht h) ((vary_bound ..).trans_lt hu)
   (fun i=>Drops.step.mp (hv i)) i
theorem fraction(ht:Transcendental K z)(hx:x∈IntermediateField.adjoin K {z}):
  ∃P Q:Polynomial K,IsCoprime Q P∧Q.Monic∧aeval z P=x*aeval z Q:=by
 obtain⟨R,hR⟩:=transfer_rat ht
 obtain⟨u,v,hx⟩:=(IntermediateField.mem_adjoin_simple_iff K x).mp hx
 let f:=aeval (RatFunc.X:RatFunc K) u/aeval (RatFunc.X:RatFunc K) v
 have hf:R f=x:=by
  rw[hx,←hR,aeval_algHom_apply,aeval_algHom_apply,←map_div₀]
 have h₁:aeval z f.denom≠0:=
  (map_ne_zero_iff _ (transcendental_iff_injective.mp ht)).mpr f.denom_ne_zero
 have h₂:x=aeval z f.num/aeval z f.denom:=by
  rw[←hR,aeval_algHom_apply,aeval_algHom_apply,←map_div₀]
  simpa only[RatFunc.aeval_X_left_eq_algebraMap,RatFunc.num_div_denom] using hf.symm
 exact⟨_,_,f.isCoprime_num_denom.symm,f.monic_denom,((eq_div_iff h₁).mp h₂).symm⟩
theorem integral(ht:Transcendental K z)(hx:x∈IntermediateField.adjoin K {z})
  (h:x^2=aeval z F):∃G:Polynomial K,aeval z G=x∧G^2=F:=by
 obtain⟨P,Q,hc,hm,he⟩:=fraction ht hx
 have hf:P^2=F*Q^2:=by
  apply transcendental_iff_injective.mp ht
  rw[map_mul,map_pow,map_pow,he,mul_pow,h]
 have hd:Q∣P^2:=by rw[hf];exact dvd_mul_of_dvd_right (dvd_pow_self Q (by decide)) _
 have hu:Q∣1:=hc.pow_right.dvd_of_dvd_mul_left (by rw[mul_one];exact hd)
 obtain⟨W,hw⟩:=hu
 have hval:aeval z (P*W)=x:=by rw[map_mul,he,mul_assoc,←map_mul,←hw,map_one,mul_one]
 refine⟨P*W,hval,transcendental_iff_injective.mp ht ?_⟩
 rw[map_pow,hval,h]
theorem root_pair(ht:Transcendental K z)(hx:x∈IntermediateField.adjoin K {z})
  (hy:y∈IntermediateField.adjoin K {z})
  (hs:y^2=ι a*x^2+ι b*x+ι c):
  ∃P Q G:Polynomial K,IsCoprime Q P∧Q.Monic∧aeval z P=x*aeval z Q ∧
   aeval z G=y*aeval z Q∧G^2=C a*P^2+C b*P*Q+C c*Q^2:=by
 obtain⟨P,Q,hc,hm,he⟩:=fraction ht hx
 have hq:aeval z Q∈IntermediateField.adjoin K {z}:=
  (IntermediateField.mem_adjoin_simple_iff K _).mpr ⟨Q,1,by rw[map_one,div_one]⟩
 have hv:(y*aeval z Q)^2=aeval z (C a*P^2+C b*P*Q+C c*Q^2):=by
  simp only[map_add,map_mul,map_pow,aeval_C,he]
  rw[mul_pow,hs]
  ring
 obtain⟨G,hg,hg'⟩:=integral ht (mul_mem hy hq) hv
 exact⟨P,Q,G,hc,hm,he,hg,hg'⟩
theorem root_size(h:∀t:K,t^2≠a)
  (hs:G^2=C a*P^2+C b*P*Q+C c*Q^2):
  P.natDegree≤Q.natDegree:=by
 by_contra! hdeg
 have hn:P≠0:=by intro hf;rw[hf,natDegree_zero] at hdeg;omega
 have ha:a≠0:=by simpa using Ne.symm (h 0)
 have he:(C a*P^2).natDegree=2*P.natDegree:=by
  rw[natDegree_C_mul ha,natDegree_pow]
 have h₀:(C b*P*Q+C c*Q^2).natDegree<(C a*P^2).natDegree:=by
  apply(natDegree_add_le ..).trans_lt
  have hu:=natDegree_mul_le (p:=C b*P) (q:=Q)
  have h₁:=natDegree_C_mul_le b P
  have h₂:=natDegree_C_mul_le c (Q^2)
  rw[natDegree_pow] at h₂
  clear * - hdeg he hu h₁ h₂; omega
 have hv:(C b*P*Q+C c*Q^2).degree<(C a*P^2).degree:=by
  by_cases hz:C b*P*Q+C c*Q^2=0
  · rw[hz,degree_zero]
    exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr (mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero _ hn)))
  exact(natDegree_lt_natDegree_iff hz).mp h₀
 have hh:=congrArg leadingCoeff hs
 rw[add_assoc,leadingCoeff_add_of_degree_lt' hv,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_pow,leadingCoeff_pow] at hh
 exact h (G.leadingCoeff/P.leadingCoeff) (by rw[div_pow,hh,mul_div_cancel_right₀ _ (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hn))])
theorem centered(hm:Q.Monic)(hd:P.natDegree≤Q.natDegree)
  (hp:0<Q.natDegree):
  ∃U:Polynomial K, ∃t:K,P=U+C t*Q∧U.natDegree<Q.natDegree:=by
 let t:=P.coeff Q.natDegree
 refine⟨P-C t*Q,t,by ring,?_⟩
 have hh:=(natDegree_sub_le P (C t*Q)).trans (max_le hd (natDegree_C_mul_le _ _))
 by_contra! he
 have hv:(P-C t*Q).coeff Q.natDegree=0:=by
  rw[coeff_sub,coeff_C_mul,hm.coeff_natDegree,mul_one];exact sub_self _
 rw[←Nat.le_antisymm hh he,coeff_natDegree,leadingCoeff_eq_zero] at hv
 rw[hv,natDegree_zero] at he
 omega
theorem monic_short(hm:Q.Monic)(hq:0<Q.natDegree):
  (coeffDer M Q).natDegree<Q.natDegree:=by
 have hl:=degree_coeffDer M Q
 by_contra! h
 have hh:(coeffDer M Q).coeff Q.natDegree=0:=by
  rw[coeffDer_coeff,hm.coeff_natDegree,Derivation.map_one_eq_zero]
 rw[←Nat.le_antisymm hl h,coeff_natDegree,leadingCoeff_eq_zero] at hh
 rw[hh,natDegree_zero] at h
 omega
theorem eval_coeffs(hz:D z=0)(hd:∀t:K,D (ι t)=ι (M t)+x*ι (e t))(P:Polynomial K):
  D (aeval z P)=aeval z (coeffDer M P)+x*aeval z (coeffDer e P):=by
 induction P using Polynomial.induction_on' with
 | add p q hp hq=>simp only[map_add,hp,hq];ring
 | monomial n t=>
  have hw (d:Derivation ℤ K K):coeffDer d ((Polynomial.X:Polynomial K)^n)=0:=by
   ext i
   rw[coeffDer_coeff,coeff_X_pow,coeff_zero]
   split<;>simp
  rw[←C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C,D.leibniz,hd,
   D.leibniz_pow,hz,smul_zero,nsmul_zero,smul_zero,zero_add,smul_eq_mul]
  rw[Derivation.leibniz,Derivation.leibniz,hw,hw,smul_zero,zero_add,
   zero_add,smul_eq_mul,smul_eq_mul,coeffDer_C,coeffDer_C,map_mul,map_mul,
   map_pow,aeval_X,aeval_C,aeval_C]
  ring
theorem velocity(ht:Transcendental K z)(hz:D z=0)
  (hd:∀t:K,D (ι t)=ι (M t)+x*ι (e t))
  (hv:y=ι d*D x+ι k*x+ι r)
  (hp:aeval z P=x*aeval z Q)(hg:aeval z G=y*aeval z Q):
  G*Q^2=C d*((coeffDer M P*Q-P*coeffDer M Q)*Q+(coeffDer e P*Q-P*coeffDer e Q)*P)+
   (C k*P+C r*Q)*Q^2:=by
 have hh:=congrArg D hp
 rw[eval_coeffs hz hd,D.leibniz,smul_eq_mul,smul_eq_mul,eval_coeffs hz hd] at hh
 apply transcendental_iff_injective.mp ht
 simp only[map_add,map_sub,map_mul,map_pow,aeval_C,hp,hg,hv]
 linear_combination -ι d*(aeval z Q)^2*hh
theorem fixed_denominator(hm:Q.Monic)(hc:IsCoprime Q P)
  (hq:0<Q.natDegree)(hd:d≠0)
  (hv:G*Q^2=C d*((coeffDer M P*Q-P*coeffDer M Q)*Q+(coeffDer e P*Q-P*coeffDer e Q)*P)+
   (C k*P+C r*Q)*Q^2):
  coeffDer e Q=0:=by
 have hdv:Q∣C d*P^2*coeffDer e Q:=by
  refine⟨C d*((coeffDer M P*Q-P*coeffDer M Q)+coeffDer e P*P)+(C k*P+C r*Q-G)*Q,?_⟩
  linear_combination hv
 have hh:=((constant_coprime Q hd).mul_right hc.pow_right).dvd_of_dvd_mul_left hdv
 exact eq_zero_of_dvd_of_natDegree_lt hh (monic_short hm hq)
theorem transverse{t:K}(hm:Q.Monic)(hc:IsCoprime Q P)
  (hd:d≠0)(hp:P=U+C t*Q)(hu:U.natDegree<Q.natDegree)
  (hv:G*Q^2=C d*((coeffDer M P*Q-P*coeffDer M Q)*Q+(coeffDer e P*Q-P*coeffDer e Q)*P)+
   (C k*P+C r*Q)*Q^2):
  coeffDer e Q=0∧coeffDer e U=coeffDer M Q ∧
   G=C d*(coeffDer M U+C t*coeffDer e U)+C (k+d*e t)*U+C (d*M t+(k+d*e t)*t+r)*Q:=by
 have hq:0<Q.natDegree:=by omega
 have he:=fixed_denominator hm hc hq hd hv
 have h₁:G*Q=C d*(coeffDer M P*Q+P*(coeffDer e U-coeffDer M Q)+P*C (e t)*Q)+
   (C k*P+C r*Q)*Q:=by
  apply mul_right_cancel₀ hm.ne_zero
  have h₀:coeffDer e P=coeffDer e U+Q*C (e t):=by
   rw[hp,map_add,Derivation.leibniz,he,smul_zero,zero_add,smul_eq_mul,coeffDer_C]
  rw[he,h₀] at hv
  linear_combination hv
 have hv':Q∣C d*P*(coeffDer e U-coeffDer M Q):=by
  refine⟨G-C d*(coeffDer M P+P*C (e t))-(C k*P+C r*Q),?_⟩
  linear_combination -h₁
 have hdiv:=((constant_coprime Q hd).mul_right hc).dvd_of_dvd_mul_left hv'
 have ht:=sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt hdiv
  ((natDegree_sub_le ..).trans_lt (max_lt ((degree_coeffDer _ _).trans_lt hu) (monic_short hm hq))))
 refine⟨he,ht,mul_right_cancel₀ hm.ne_zero ?_⟩
 rw[hp,ht,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,coeffDer_C] at h₁
 rw[ht]
 simp only[map_add,map_mul]
 linear_combination h₁
theorem factor_drops(he:coeffDer e Q=0)(hn:Q≠0)
  (h:∀i,Drops e n ((Q*F).coeff i)):∀i,Drops e n (F.coeff i):=by
 induction n generalizing F with
 | zero=>
  have hv:coeffDer e (Q*F)=0:=by ext i;exact h i
  rw[Derivation.leibniz,he,smul_zero,add_zero,smul_eq_mul] at hv
  have hh:=(mul_eq_zero.mp hv).resolve_left hn
  intro i
  change e _=0
  rw[←coeffDer_coeff,hh,coeff_zero]
 | succ n ih=>
  have hh:coeffDer e (Q*F)=Q*coeffDer e F:=by
   rw[Derivation.leibniz,he,smul_zero,add_zero,smul_eq_mul]
  intro i
  rw[Drops.step,←coeffDer_coeff]
  exact ih (by intro j;rw[←hh];exact Drops.step.mp (h j)) i
theorem remainder_drops(he:coeffDer e Q=0)(hn:Q≠0)(ha:a≠0)
  (hr:2*a*r=e a)(ha':Drops e 2 a)
  (hg:∀i,Dies e r 2 (V.coeff i))(hp:∀i,Drops e 2 (U.coeff i))
  (hf:Q*F=V^2-C a*U^2):∀i,Drops e 6 (F.coeff i):=by
 apply factor_drops he hn
 intro i
 rw[hf,sq,sq,coeff_sub,coeff_C_mul,coeff_mul,coeff_mul]
 refine Drops.sub (sum_drops _ _ ?_) (Drops.mul (n:=2) (m:=4) ha' (sum_drops _ _ ?_))
 · intro j;exact(hg _).pair (hg _) ha hr ha'
 · intro j;exact(hp _).mul (hp _)
theorem minor_exists(hc:IsCoprime Q U)(hq:0<Q.natDegree)
  (hn:∀l:K,V≠C l*U):
  ∃i j,V.coeff i*U.coeff j-V.coeff j*U.coeff i≠0:=by
 by_contra! h
 have hpn:U≠0:=by
  intro hx
  rw[hx] at hc
  have hd:Q∣1:=by
   obtain⟨A,B,hb⟩:=hc
   rw[mul_zero,add_zero] at hb
   exact⟨A,by rw[←hb,mul_comm]⟩
  have:=natDegree_le_of_dvd hd one_ne_zero
  rw[natDegree_one] at this
  omega
 let j:=U.natDegree
 have hj:U.coeff j≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hpn
 apply hn (V.coeff j/U.coeff j)
 ext i
 rw[coeff_C_mul,div_mul_eq_mul_div,eq_div_iff hj]
 exact sub_eq_zero.mp (h i j)
theorem mixed(hm:Q.Monic)(he:coeffDer e Q=0)
  (hu:U.natDegree<Q.natDegree)(hv:V.natDegree<Q.natDegree)
  (hf:F=C a*U-C b*V+C c*Q)
  (hd:∀i,Drops e 6 (F.coeff i)):
  ∀i,Drops e 6 (a*U.coeff i-b*V.coeff i):=by
 have hc:Drops e 6 c:=by
  have hh:=hd Q.natDegree
  rw[hf,coeff_add,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_C_mul,
   coeff_eq_zero_of_natDegree_lt hu,coeff_eq_zero_of_natDegree_lt hv,
   hm.coeff_natDegree,mul_zero,mul_zero,sub_zero,zero_add,mul_one] at hh
  exact hh
 intro i
 have hq:Drops e 0 (Q.coeff i):=by
  change e _=0
  rw[←coeffDer_coeff,he,coeff_zero]
 have hh:=(hd i).sub (hc.mul hq)
 rw[hf,coeff_add,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_C_mul,add_sub_cancel_right] at hh
 exact hh
theorem eliminate{u v X₁ X₂ Y₁ Y₂ L t s:K}
  (h₂:(2:K)≠0)(ha:a≠0)(ha':Drops e 2 a)(hr:2*a*r=e a)
  (hb:Drops e 4 b)(hd:Drops e 0 d)
  (h₁:Dies e r 2 X₁)(h₂':Dies e r 2 X₂)
  (hu:Drops e 2 u)(hv:Drops e 2 v)
  (hy₁:Drops e 3 Y₁)(hy₂:Drops e 3 Y₂)
  (he:X₁=d*(Y₁+t*e u)+L*u)(hf:X₂=d*(Y₂+t*e v)+L*v)
  (hm₁:Drops e 6 ((2*a*t+b)*u-2*s*X₁))
  (hm₂:Drops e 6 ((2*a*t+b)*v-2*s*X₂))
  (hn:X₁*v-X₂*u≠0):
  ∃w,w≠0∧Dies e r 11 w∧Drops e 12 w:=by
 let W:=X₁*v-X₂*u
 have hw:Dies e r 4 W:=(h₁.mul hv).sub (h₂'.mul hu)
 have hc:Drops e 0 (2:K):=by change e 2=0;rw[show(2:K)=1+1 by norm_num,map_add];simp
 have hA:=hc.left ha'
 refine⟨W*W*(2*a),mul_ne_zero (mul_ne_zero hn hn) (mul_ne_zero h₂ ha),?_,
  (hw.pair hw ha hr ha').mul hA⟩
 have hW:W=d*(Y₁*v-Y₂*u)+t*(d*(e u*v-e v*u)):=by
  unfold W;rw[he,hf];ring
 have hJ:X₁*((2*a*t+b)*v-2*s*X₂)-X₂*((2*a*t+b)*u-2*s*X₁)=(2*a*t+b)*W:=by
  unfold W;ring
 have hj:Dies e r 8 ((2*a*t+b)*W):=by
  rw[←hJ];exact(h₁.mul hm₂).sub (h₂'.mul hm₁)
 have hi:Drops e 3 (d*(e u*v-e v*u)):=hd.left
  (((Drops.step.mp hu).mul hv).sub ((Drops.step.mp hv).mul hu))
 have hl:Drops e 5 (d*(Y₁*v-Y₂*u)):=hd.left ((hy₁.mul hv).sub (hy₂.mul hu))
 convert (hw.mul ((hA.mul hl).sub (hb.mul hi))).add (hj.mul hi) using 1
 linear_combination W*(2*a)*hW
theorem conic_minor(ht:Transcendental K z)(hz:D z=0)
  (hd:∀t:K,D (ι t)=ι (M t)+x*ι (e t))
  (hM:∀t n,Drops e n t→Drops e (n+1) (M t))
  (hx:x∈IntermediateField.adjoin K {z})(hy:y∈IntermediateField.adjoin K {z})
  (hx':∀t:K,x≠ι t)(hy':∀u v:K,y≠ι u*x+ι v)
  (h₂:(2:K)≠0)(hn:∀t:K,t^2≠a)
  (hb:Drops e 4 b)(ha':Drops e 2 a)
  (hs:y^2=ι a*x^2+ι b*x+ι c)
  (hv:y=ι d*D x+ι k*x+ι r)
  (hd₀:d≠0)(he₀:e d=0):
  ∃v,v≠0∧Dies e (e a/(2*a)) 11 v∧Drops e 12 v:=by
 obtain⟨P,Q,G,hc,hm,hp,hg,hs'⟩:=root_pair ht hx hy hs
 have he:=velocity ht hz hd hv hp hg
 have hdeg:=root_size hn hs'
 have ha:a≠0:=by simpa using Ne.symm (hn 0)
 have hnq:aeval z Q≠0:=(map_ne_zero_iff _ (transcendental_iff_injective.mp ht)).mpr hm.ne_zero
 have hq:0<Q.natDegree:=by
  by_contra! h
  have h₀:P=C (P.coeff 0):=eq_C_of_natDegree_eq_zero (by omega)
  have h₁:Q=C (Q.coeff 0):=eq_C_of_natDegree_eq_zero (by omega)
  rw[h₁,aeval_C] at hnq
  rw[h₀,h₁,aeval_C,aeval_C] at hp
  exact hx' (P.coeff 0/Q.coeff 0) (by rw[map_div₀,hp,mul_div_cancel_right₀ _ hnq])
 obtain⟨U,t,hu,hl⟩:=centered hm hdeg hq
 obtain⟨hq₀,h₁,h₂'⟩:=transverse hm hc hd₀ hu hl he
 let L:=k+d*e t
 let J:=d*M t+L*t+r
 let V:=C d*(coeffDer M U+C t*coeffDer e U)+C L*U
 have hg':G=V+C J*Q:=h₂'
 have hc':IsCoprime Q U:=by
  rw[hu] at hc
  simpa[add_assoc] using hc.add_mul_right_right (-C t)
 let E₁:=C (2*a*t+b)*U-C (2*J)*V+C (a*t^2+b*t+c-J^2)*Q
 have he₁:Q*E₁=V^2-C a*U^2:=by
  rw[hu,hg'] at hs'
  unfold E₁
  simp only[map_add,map_sub,map_mul,map_pow,map_ofNat]
  linear_combination -hs'
 have hs₀:Q∣V^2-C a*U^2:=⟨E₁,he₁.symm⟩
 have hdu (i:ℕ):Drops e 2 (U.coeff i):=by
  have hh:=congrArg (fun f:Polynomial K=>f.coeff i) h₁
  change e (U.coeff i)=M (Q.coeff i) at hh
  rw[Drops.step,hh]
  have hq':e (Q.coeff i)=0:=by rw[←coeffDer_coeff,hq₀,coeff_zero]
  exact hM _ 0 hq'
 have hdegV:V.natDegree<Q.natDegree:=by
  refine(natDegree_add_le ..).trans_lt (max_lt ((natDegree_C_mul_le _ _).trans_lt ?_)
   ((natDegree_C_mul_le _ _).trans_lt hl))
  exact(natDegree_add_le ..).trans_lt (max_lt ((degree_coeffDer _ _).trans_lt hl)
   ((natDegree_C_mul_le _ _).trans_lt ((degree_coeffDer _ _).trans_lt hl)))
 have hLambda:2*a*(e a/(2*a))=e a:=by rw[mul_div_cancel₀ _ (mul_ne_zero h₂ ha)]
 have hgv:=vanish hq₀ hc' (tangent hq₀ hc' ha h₂ hLambda hs₀)
  (U:=V) (V:=U) (by rw[mul_comm U,sub_self];exact dvd_zero _) hdegV hdu
 have hmix:=mixed hm hq₀ hl hdegV (show E₁=C (2*a*t+b)*U-C (2*J)*V+C (a*t^2+b*t+c-J^2)*Q from rfl)
  (remainder_drops hq₀ hm.ne_zero ha hLambda ha' hgv hdu he₁)
 have hlv:∀l:K,V≠C l*U:=by
  intro l hv'
  apply hy' l (J-l*t)
  apply mul_right_cancel₀ hnq
  rw[←hg,hg',hv',map_add,map_mul,map_mul,aeval_C,aeval_C,map_sub,map_mul]
  rw[hu,map_add,map_mul,aeval_C] at hp
  linear_combination ι l*hp
 obtain⟨i,j,hij⟩:=minor_exists hc' hq hlv
 have hi (i:ℕ):V.coeff i=d*(M (U.coeff i)+t*e (U.coeff i))+L*U.coeff i:=by
  simp only[V,coeff_add,coeff_C_mul,coeffDer_coeff]
 exact eliminate h₂ ha ha' hLambda hb he₀ (hgv i) (hgv j) (hdu i) (hdu j)
  (hM _ 2 (hdu i)) (hM _ 2 (hdu j)) (hi i) (hi j) (hmix i) (hmix j) hij
end Aster71.Plane.Conic
end
end
section
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
variable{K:Type} [Field K][Algebra K Φ]
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{G A₀ P₀ Q₀ Δ W:MvPolynomial Coord E}
open GCDMonoid
variable{A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁:MvPolynomial Coord E}
variable{D₁ L L':Derivation ℤ Φ Φ}
variable{G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀:Φ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
local notation "SS" => (MvPolynomial.X 2 : MvPolynomial Coord E)
local notation "pd" => MvPolynomial.pderiv
variable{R:MvPolynomial Coord E}
variable{U₂ V₂ J₂:MvPolynomial Coord E}
namespace Conic
def within(φ:MvPolynomial Coord E →ₐ[E] Φ)(δ:Derivation ℤ Φ Φ)
  (h:∀{x:Φ},x∈base φ 2→δ x∈base φ 2):
  Derivation ℤ (base φ 2) (base φ 2) where
 toLinearMap:={
  toFun:=fun x=>⟨δ x,h x.property⟩
  map_add':=fun x y=>Subtype.ext (map_add δ (x:Φ) y)
  map_smul':=fun k x=>Subtype.ext (map_smul δ.toLinearMap k (x:Φ))
 }
 map_one_eq_zero':=Subtype.ext (Derivation.map_one_eq_zero δ)
 leibniz':=fun x y=>Subtype.ext (δ.leibniz (x:Φ) y)
theorem descend(φ:MvPolynomial Coord E →ₐ[E] Φ)(δ:Derivation ℤ Φ Φ)
  (h:∀{x:Φ},x∈base φ 2→δ x∈base φ 2)
  (n:ℕ)(u:base φ 2):
  Drops (within φ δ h) n u↔Drops δ n (u:Φ):=by
 induction n generalizing u with
 | zero=>
  change within φ δ h u=0↔δ (u:Φ)=0
  exact⟨fun h=>congrArg Subtype.val h,fun h=>Subtype.ext h⟩
 | succ n ih=>
  rw[Drops.step,Drops.step,ih];rfl
theorem descend_shift(φ:MvPolynomial Coord E →ₐ[E] Φ)(δ:Derivation ℤ Φ Φ)
  (h:∀{x:Φ},x∈base φ 2→δ x∈base φ 2)
  (n:ℕ)(c u:base φ 2):
  Dies (within φ δ h) c n u→Dies δ (c:Φ) n (u:Φ):=by
 induction n generalizing u with
 | zero=>
  change shift _ _ u=0→shift δ (c:Φ) (u:Φ)=0
  exact fun h=>congrArg Subtype.val h
 | succ n ih=>
  rw[Dies.step,Dies.step]
  exact ih _
theorem nonsquare(hp:Banner.principal φ H)(hH:φ (pd 3 H)≠0)
  (hact:active (P*Q) 2)
  (hP:Squarefree P)(hn:P*Q≠0)
  (hu:Q.degreeOf 1<P.degreeOf 1)(x:base φ 2):(x:Φ)^2≠φ (P*Q):=by
 intro he
 obtain⟨L,M,hl,hm,hnm,h⟩:=chart_base x.property
 have hm':M≠0:=fun h=>hnm (by rw[h,map_zero])
 have hx:L*L=P*Q*(M*M):=by
  apply low_injective hp hH
   (mult_active (hl.weaken Dp) (hl.weaken Dp))
   (mult_active hact (mult_active (hm.weaken Dp) (hm.weaken Dp)))
  rw[map_mul,map_mul,map_mul φ M,h,←he];ring
 obtain⟨R,S,T,h₀,h₁,hc⟩:=peel L M
 rw[h₁] at hm'
 have hv:S^2=P*Q*T^2:=by
  apply mul_left_cancel₀ (pow_ne_zero 2 (left_ne_zero_of_mul hm'))
  rw[h₀,h₁] at hx
  linear_combination hx
 have hs:P∣S:=(hP.dvd_pow_iff_dvd (by decide:2≠0)).mp (by
  rw[hv];exact dvd_mul_of_dvd_left (dvd_mul_right ..) _)
 have hh:P∣Q:=by
  apply(hc.of_dvd_left hs).pow_right.dvd_of_dvd_mul_right (z:=T^2)
  obtain⟨U,hU⟩:=hs
  refine⟨U^2,mul_left_cancel₀ (left_ne_zero_of_mul hn) ?_⟩
  rw[hU] at hv
  linear_combination -hv
 obtain⟨U,hU⟩:=hh
 have hn':=right_ne_zero_of_mul hn
 rw[hU] at hn' hu
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn')] at hu
 omega
set_option maxHeartbeats 4800000 in
theorem conic_rate[CharP Φ 2130706433][CharP E 2130706433]
  (hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)(hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2)(hg:G.degreeOf 3=1)
  (hf:Flow φ d₀ D₀)(hz:D₀ z=0)(ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (ha:active A₀ 0)(ha':φ A₀≠0)
  (hb:active B₁ 2)(hb':B₁.weightedTotalDegree Fin.val≤3)
  (h₂:G=A₀*TT+B₁)(hα:active P 1)(hβ:active Q 1)
  (hγ:active R 1)(hP:P.degreeOf 1≤2)(hQ:Q.degreeOf 1≤4)
  (hns:∀t:base φ 2,(t:Φ)^2≠φ P)
  (hsq:(2*φ G)^2=φ P*axis φ 2^2+φ Q*axis φ 2+φ R):
  P∣(pd 1 P)^24:=by
 obtain⟨δ,h,hδ⟩:=first_partial hp hφ hH
 let K:=base φ 2
 let e:=within φ δ (fun {x} hx=>h.keeps hx)
 let M:=within φ (removeAxis φ D₀ δ) (fun {x} hx=>hf.removed h hx)
 have he (n:ℕ) (u:K):Drops e n u↔Drops δ n (u:Φ):=descend φ δ _ n u
 have hm (t:K) (n:ℕ) (ht:Drops e n t):Drops e (n+1) (M t):=by
  exact(he _ _).mpr (hf.bound_remove h t.property ((he _ _).mp ht))
 have hd₀ (t:K):D₀ (algebraMap K Φ t)=algebraMap K Φ (M t)+axis φ 2*algebraMap K Φ (e t):=
  (sub_add_cancel (D₀ (t:Φ)) (axis φ 2*δ t)).symm
 have hB:=val_bound B₁
 obtain⟨h₃,h₄,h₅⟩:=short_decompose hb (by clear * - hb' hB; omega)
 let a:K:=⟨φ P,short_base φ hα⟩
 let b:K:=⟨φ Q,short_base φ hβ⟩
 let c:K:=⟨φ R,short_base φ hγ⟩
 let d:K:=⟨2*φ A₀,mul_mem (by norm_num) (short_base φ (ha.weaken Dp))⟩
 let k:K:=⟨2*φ (pd 2 B₁),mul_mem (by norm_num) (short_base φ h₃)⟩
 let r:K:=⟨2*φ (B₁-SS*pd 2 B₁),mul_mem (by norm_num) (short_base φ h₄)⟩
 have hn₂:(2:Φ)≠0:=by
  rw[show(2:Φ)=(2:ℕ) by norm_num,Ne,CharP.cast_eq_zero_iff Φ 2130706433];decide
 have hnx:∀t:K,axis φ 2≠algebraMap K Φ t:=by
  intro t he
  have hu:Transcendental K (axis φ 2):=axis_trans (independent hp hH) 2
  exact hu (by rw[he];exact isIntegral_algebraMap.isAlgebraic)
 have hny:∀u v:K,2*φ G≠algebraMap K Φ u*axis φ 2+algebraMap K Φ v:=by
  intro u v he
  have hv:2*φ G∈floorRing φ:=by
   rw[he]
   exact add_mem (mul_mem (floor_base u.property) (floor_active φ
    (show active SS 2 from by intro i hi;exact le_of_eq (by simpa using hi)))) (floor_base v.property)
  have h₀:(2:Φ)⁻¹∈floorRing φ:=floor_base (inv_mem (by norm_num))
  have hu:=mul_mem h₀ hv
  rw[inv_mul_cancel_left₀ hn₂] at hu
  exact quadratic_out hp hd hg hu
 have hv:2*φ G=algebraMap K Φ d*D₀ (axis φ 2)+algebraMap K Φ k*axis φ 2+algebraMap K Φ r:=by
  change 2*φ G=2*φ A₀*D₀ (axis φ 2)+2*φ (pd 2 B₁)*axis φ 2+2*φ (B₁-SS*pd 2 B₁)
  rw[show D₀ (axis φ 2)=φ TT from hf.next 2 Dp,h₂,map_add,map_mul,map_sub,map_mul]
  unfold axis;ring
 have hd':d≠0:=fun h=>mul_ne_zero hn₂ ha' (congrArg Subtype.val h)
 have hed:e d=0:=by
  apply Subtype.ext
  change δ (2*φ A₀)=0
  rw[δ.leibniz,smul_eq_mul,smul_eq_mul,hδ _ (ha.weaken Dp),ha.silent Dp,map_zero,
   show δ 2=0 by rw[show(2:Φ)=1+1 by norm_num,map_add];simp]
  ring
 have hna:∀t:K,t^2≠a:=by
  intro t h
  exact hns t ((map_pow (algebraMap K Φ) t 2).symm.trans (congrArg (algebraMap K Φ) h))
 have hnk:(2:K)≠0:=by
  intro hh;apply hn₂
  simpa only[map_ofNat,map_zero] using congrArg (algebraMap K Φ) hh
 have hb₀:Drops e 4 b:=(he _ _).mpr (vanish_rate hδ (hβ.weaken Dp) hQ)
 have ha₀:Drops δ 2 (φ P):=vanish_rate hδ (hα.weaken Dp) hP
 obtain⟨v,hv₀,hw,hm'⟩:=conic_minor ht hz hd₀ hm hs
  (hf.generated hφ hz hs (2*φ G)) hnx hny hnk hna hb₀ ((he _ a).mpr ha₀) (c:=c) hsq hv hd' hed
 have hp₀:φ P≠0:=by simpa using Ne.symm (hns 0)
 have hw':Dies δ (δ (φ P)/(2*φ P)) 11 (v:Φ):=descend_shift φ δ (fun {x} hx=>h.keeps hx) 11 (e a/(2*a)) v hw
 exact force (r₁:=δ (φ P)/(2*φ P)) (y:=(v:Φ)) hp hH hδ (hα.weaken Dp) ha₀ (by rw[mul_div_cancel₀ _ (mul_ne_zero hn₂ hp₀)])
  (fun h=>hv₀ (Subtype.ext h)) ((he _ _).mp hm') hw'
theorem first_only[CharP E 2130706433]
  (hd:P.degreeOf 2≤4)(h:pd 2 (pd 2 P)=0):P.degreeOf 2≤1:=by
 have hh:=degreeOf_pderiv_le_sub_one 2 P
 have hj:(pd 2 P).degreeOf 2=0:=by
  by_contra he
  exact partial_drop (by omega) he h
 have hl:=degreeOf_mul_le 2 SS (pd 2 P)
 rw[degreeOf_X_self,hj] at hl
 have hv:=degreeOf_sub_le 2 P (SS*pd 2 P)
 have he:(P-SS*pd 2 P).degreeOf 2=0:=by
  by_contra he
  apply partial_drop (by clear * - hd hl hv he; omega) he
  rw[map_sub,pderiv_mul,pderiv_X_self,h];ring
 have hu:=degreeOf_add_le 2 (P-SS*pd 2 P) (SS*pd 2 P)
 rw[sub_add_cancel] at hu
 clear * - hd hl he hu; omega
theorem shape[CharP E 2130706433](hΔ:active Δ 2)(hw:WeightCap Fin.val 6 Δ)
  (hd:Δ.degreeOf 2=2)(hP:P=pd 2 (pd 2 Δ)+pd 2 (pd 2 Δ)):
  active P 1∧P≠0∧P.degreeOf 1≤2 ∧
  ∃Q R:MvPolynomial Coord E,active Q 1∧active R 1∧Q.degreeOf 1≤4 ∧
   Δ+Δ+(Δ+Δ)=P*SS^2+Q*SS+R:=by
 have hd':=degreeOf_pderiv_le_sub_one 2 Δ
 have hd'':=degreeOf_pderiv_le_sub_one 2 (pd 2 Δ)
 have hh:active (pd 2 (pd 2 Δ)) 1:=low_shorten (active_pd (j:=2) (active_pd (j:=2) hΔ)) (by clear * - hd hd' hd''; omega)
 have hp:active P 1:=by
  rw[hP]
  exact kept_iff.mp ((kept_iff.mpr hh).add (kept_iff.mpr hh))
 have hs:active SS 2:=by intro i hi;exact le_of_eq (by simpa using hi)
 have hc:WeightCap Fin.val 2 P:=by
  rw[hP]
  exact((hw.pd 2).pd 2).add ((hw.pd 2).pd 2)
 have ht:=val_axis P 1
 have hvc:P.weightedTotalDegree Fin.val≤2:=Finset.sup_le_iff.mpr hc
 change 1*P.degreeOf 1≤_ at ht
 refine⟨hp,?_,by clear * - hvc ht; omega,?_⟩
 · have hn:pd 2 (pd 2 Δ)≠0:=by
    intro h;have:=first_only (by omega) h;omega
   have h₂:(2:E)≠0:=by
    rw[show(2:E)=(2:ℕ) by norm_num,Ne,CharP.cast_eq_zero_iff E 2130706433];decide
   rw[hP,←two_mul]
   exact mul_ne_zero (show(2:MvPolynomial Coord E)≠0 from by
    simpa only[map_ofNat] using (map_ne_zero_iff (C (σ:=Coord)) (C_injective _ _)).mpr h₂) hn
 let F:=Δ+Δ+(Δ+Δ)-SS*(SS*P)
 have hcap:WeightCap Fin.val 6 F:=
  ((hw.add hw).add (hw.add hw)).sub ((WeightCap.var 2).mul ((WeightCap.var 2).mul hc))
 have hact:active F 2:=
  kept_iff.mp (((kept_iff.mpr hΔ).add (kept_iff.mpr hΔ)).add
   ((kept_iff.mpr hΔ).add (kept_iff.mpr hΔ)) |>.sub
    (kept_iff.mpr (mult_active hs (mult_active hs (hp.weaken Dp)))))
 have hdeg:F.degreeOf 2≤1:=by
  have hl:F.weightedTotalDegree Fin.val≤6:=Finset.sup_le_iff.mpr hcap
  apply first_only (by have:=val_bound F;clear * - hl this; omega)
  unfold F
  simp only[map_sub,map_add,pderiv_mul,pderiv_X_self,hp.silent (show(1:Coord)<2 by decide),
   mul_zero,add_zero,one_mul]
  linear_combination -2*hP
 obtain⟨h₁,h₂,h₃⟩:=short_decompose hact hdeg
 refine⟨_,_,h₁,h₂,?_,?_⟩
 · have hv:WeightCap Fin.val 4 (pd 2 F):=hcap.pd 2
   simpa using (val_axis (pd 2 F) 1).trans
    (show(pd 2 F).weightedTotalDegree Fin.val≤4 from Finset.sup_le_iff.mpr hv)
 unfold F;ring
theorem degree_companion[CharP E 2130706433](hP:Squarefree P)
  (hn:P*Q≠0)(hu:(P*Q).degreeOf 1≤4)
  (hd:P*Q∣(pderiv 1 (P*Q))^24):P.degreeOf 1≤Q.degreeOf 1:=by
 have hp:=left_ne_zero_of_mul hn
 have hq:=right_ne_zero_of_mul hn
 have hh:P∣pderiv 1 (P*Q):=
  (hP.dvd_pow_iff_dvd (by decide:24≠0)).mp ((dvd_mul_right ..).trans hd)
 rw[pderiv_mul] at hh
 have h:P∣Q*pderiv 1 P:=by
  simpa[mul_comm] using ((dvd_add_left (dvd_mul_right P (pderiv 1 Q))).mp
   (show P∣Q*pderiv 1 P+P*pderiv 1 Q by simpa[add_comm,mul_comm] using hh))
 rw[degreeOf_mul_eq hp hq] at hu
 obtain⟨j,hj,hj'⟩:=final_term hp (ι:=1) (by omega)
 let d:=(pderiv (R:=E) (σ:=Coord) 1).restrictScalars ℤ
 have he:P∣Q*(pderiv 1)^[j] P:=iterated_pole (D:=d) hP h j
 obtain⟨U,hU⟩:=he
 have hv:P*U≠0:=hU ▸ mul_ne_zero hq hj
 have hm:=congrArg (degreeOf (1:Coord)) hU
 rw[degreeOf_mul_eq hq hj,hj',degreeOf_mul_eq hp (right_ne_zero_of_mul hv)] at hm
 omega
theorem quadratic_price[CharP Φ 2130706433][CharP E 2130706433]
  (hp:Banner.principal φ H)(hφ:Fractions φ.toRingHom)(hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2)(hg:G.degreeOf 3=1)
  (hf:Flow φ d₀ D₀)(hz:D₀ z=0)(ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (ha:active A₀ 0)(ha':φ A₀≠0)
  (hb:active B₁ 2)(hb':B₁.weightedTotalDegree Fin.val≤3)
  (hΔ:active Δ 2)(hw:Δ.weightedTotalDegree Fin.val≤6)
  (h₁:(φ G)^2=φ Δ)(h₂:G=A₀*TT+B₁)
  (hΔ':Δ=P*Q)(hn:Δ≠0)
  (hh:P.degreeOf 2<Q.degreeOf 2)(hsq:Squarefree P)(hdeg:Δ.degreeOf 2=2):
  P.weightedTotalDegree Fin.val≤1:=by
 have hn':P*Q≠0:=by rwa[←hΔ']
 have hu:P.degreeOf 2=0:=by
  rw[hΔ',degreeOf_mul_eq (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn')] at hdeg
  omega
 have hp₁:=low_shorten (low_factor (by rwa[←hΔ']) hn').1 hu
 let L:=pd 2 (pd 2 Q)+pd 2 (pd 2 Q)
 have he:P*L=pd 2 (pd 2 Δ)+pd 2 (pd 2 Δ):=by
  rw[hΔ',pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero hu,zero_mul,zero_add,pderiv_mul,
   pderiv_eq_zero_of_degreeOf_eq_zero hu,zero_mul,zero_add]
  unfold L;ring
 obtain⟨hl,hnl,hsize,R,F,hr,hf',hv,hshape⟩:=
  shape hΔ (Finset.sup_le_iff.mp hw) hdeg he
 by_contra! h
 have ht₀:=affine_weight hp₁
 have hd':=hsize
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hnl) (right_ne_zero_of_mul hnl)] at hd'
 have hu':L.degreeOf 1<P.degreeOf 1:=by clear * - h ht₀ hd'; omega
 have hv':(2*φ G)^2=φ (P*L)*axis φ 2^2+φ R*axis φ 2+φ F:=by
  have hh:=congrArg φ hshape
  simp only[map_add,map_mul,map_pow] at hh
  rw[map_mul φ P L]
  unfold axis
  linear_combination hh+4*h₁
 have hx:=conic_rate hp hφ hH hd hg hf hz ht hs ha ha' hb hb' h₂ hl hr hf' hsize hv
  (nonsquare hp hH (hl.weaken Dp) hsq hnl hu') hv'
 exact hu'.not_ge (degree_companion hsq hnl (by omega) hx)
end Conic
end Aster71.Plane
end
end
section
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable {v:Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
variable {K:Type} [Field K] [Algebra K Φ]
variable {ι:Coord} {ν:Coord →₀ ℕ}
variable {d₀:Derivation ℤ E E} {D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable {G A₀ P₀ Q₀ Δ W:MvPolynomial Coord E}
open GCDMonoid
variable {A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁:MvPolynomial Coord E}
variable {D₁ L L':Derivation ℤ Φ Φ}
variable {G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀:Φ}
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
local notation "SS" => (MvPolynomial.X 2 : MvPolynomial Coord E)
local notation "pd" => MvPolynomial.pderiv
variable {R:MvPolynomial Coord E}
variable {U₂ V₂ J₂:MvPolynomial Coord E}
namespace ClearRate
variable {F K₁ N₁ J:MvPolynomial Coord E}
local notation "cap" => WeightCap (fun _ : Coord => 1)
theorem two [CharP E 2130706433]:(2:MvPolynomial Coord E)≠0:=by
 have h:(2:E)≠0:=by
  rw[show(2:E)=(2:ℕ) by norm_num,Ne,CharP.cast_eq_zero_iff E 2130706433];decide
 simpa only[map_ofNat] using (map_ne_zero_iff (C (σ:=Coord)) (C_injective _ _)).mpr h
theorem two_cap:cap 0 (2:MvPolynomial Coord E):=by
 simpa only[map_ofNat] using WeightCap.const (w:=fun _:Coord=>1) (2:E)
theorem path {n} (d:Derivation ℤ E E) (h:cap n F):cap n (pathD d F):=
 dr_cap d _ _ (WeightCap.one.mono (Nat.zero_le _)) (after_one 2) h
theorem first_bounds [CharP E 2130706433]
  (ha:active A₀ 0) (hB:B₁.weightedTotalDegree Fin.val≤3)
  (he:Δ=B₁^2-A₀*C₁) (hl:Δ.degreeOf 2=1)
  (hC:cap b C₁) (hb:8≤b):
  2*(pd 2 B₁).totalDegree≤A₀.totalDegree+b-2 ∧
  (pd 2 Δ).totalDegree≤ max (B₁.totalDegree+(pd 2 B₁).totalDegree) (A₀.totalDegree+b-1) ∧
  2*B₁.totalDegree≤ max Δ.totalDegree (A₀.totalDegree+b):=by
 have h₀:=ha.silent (show(0:Coord)<2 by decide)
 have hc:pd 2 (pd 2 Δ)=0:=
  pderiv_eq_zero_of_degreeOf_eq_zero (by have:=degreeOf_pderiv_le_sub_one 2 Δ;omega)
 have hb':pd 2 (pd 2 B₁)=0:=
  pderiv_eq_zero_of_degreeOf_eq_zero (by
   have:=degreeOf_pderiv_le_sub_one 2 B₁;have:=val_bound B₁;omega)
 have hh:pd 2 Δ=2*B₁*pd 2 B₁-A₀*pd 2 C₁:=by
  rw[he,sq,map_sub,pderiv_mul,pderiv_mul,h₀];ring
 have ha₁:=WeightCap.of_total (le_rfl:A₀.totalDegree≤_)
 have hb₁:=WeightCap.of_total (le_rfl:B₁.totalDegree≤_)
 refine⟨?_,?_,?_⟩
 · have eq:2*(pd 2 B₁*pd 2 B₁)=A₀*pd 2 (pd 2 C₁):=by
    rw[he,sq,map_sub,pderiv_mul,pderiv_mul,h₀,zero_mul,zero_add,map_sub,
     map_add,pderiv_mul,pderiv_mul,pderiv_mul,h₀,hb'] at hc
    linear_combination hc
   by_cases hz:pd 2 B₁=0
   · simp[hz]
   have hv:cap (A₀.totalDegree+b-2) (2*(pd 2 B₁*pd 2 B₁)):=by
    rw[eq]
    exact(ha₁.mul ((hC.pd 2).pd 2)).mono (by change _+(b-1-1)≤_;omega)
   have hdeg:=total_of_cap hv
   rw[totalDegree_mul_of_isDomain two (mul_ne_zero hz hz),totalDegree_mul_of_isDomain hz hz] at hdeg
   omega
 · apply total_of_cap
   rw[hh]
   have ht:=WeightCap.of_total (le_rfl:(pd 2 B₁).totalDegree≤_)
   exact(((two_cap.mul hb₁).mul ht).mono (by omega)).sub
    ((ha₁.mul (hC.pd 2)).mono (by change A₀.totalDegree+(b-1)≤_;clear * - hb; omega))
 by_cases hn:B₁=0
 · simp[hn]
 have hv:cap (max Δ.totalDegree (A₀.totalDegree+b)) (B₁*B₁):=by
  rw[←sq,sub_eq_iff_eq_add'.mp he.symm]
  exact((ha₁.mul hC).mono (le_max_right ..)).add
   ((WeightCap.of_total (le_rfl:Δ.totalDegree≤_)).mono (le_max_left ..))
 have hd:=total_of_cap hv
 rw[totalDegree_mul_of_isDomain hn hn] at hd
 omega
theorem lower_rate [CharP E 2130706433]
  (ha:active A₀ 0) (hB:B₁.weightedTotalDegree Fin.val≤3)
  (he:Δ=B₁^2-A₀*C₁) (hl:Δ.degreeOf 2=1)
  (hA:A₀.totalDegree≤b-2) (hb₁:B₁.totalDegree≤b-1)
  (hC:cap b C₁) (hb:8≤b)
  (hn:K₁≠0) (hq:Q≠0)
  (h₁:A₀.totalDegree+3≤Q.totalDegree+K₁.totalDegree)
  (h₂:A₀.totalDegree+Δ.totalDegree+2≤Q.totalDegree+K₁.totalDegree+(pd 2 Δ).totalDegree)
  (hc:Q*(K₁*N₁)=pathD d₀ Δ*(A₀*TT+B₁)-pd 2 Δ*(B₁*TT+C₁)-2*Δ*headRise d₀ A₀ B₁):
  cap (1+(2*b-5)) N₁:=by
 obtain⟨hl₁,hl₂,hl₃⟩:=first_bounds ha hB he hl hC hb
 let k:=max A₀.totalDegree (pd 2 B₁).totalDegree
 have hk:k≤b-2:=by unfold k;clear * - hA hb hl₁ hl₃; omega
 have hs:k+B₁.totalDegree+b≤Q.totalDegree+K₁.totalDegree+(1+(2*b-5)):=by
  unfold k
  clear * - hb₁ hb h₁ h₂ hl₁ hl₂ hl₃; omega
 have hv:pd 2 Δ=2*B₁*pd 2 B₁-A₀*pd 2 C₁:=by
  rw[he,sq,map_sub,pderiv_mul,pderiv_mul,ha.silent (show(0:Coord)<2 by decide)];ring
 have hX:Q*(K₁*N₁)=A₀*(2*pathD d₀ B₁*(B₁*TT+C₁)-pathD d₀ C₁*(A₀*TT+B₁)
   + pd 2 C₁*(B₁*TT+C₁)+(pathD d₀ A₀+2*pd 2 B₁)*(C₁*TT)) -
   (pathD d₀ A₀+2*pd 2 B₁)*B₁*(C₁+2*B₁*TT):=by
  rw[hc,hv,he,map_sub,Derivation.leibniz_pow,Derivation.leibniz]
  simp only[smul_eq_mul,nsmul_eq_mul,headRise]
  ring
 have ha₁:=WeightCap.of_total (le_rfl:A₀.totalDegree≤_)
 have ht:=WeightCap.of_total (le_rfl:B₁.totalDegree≤_)
 have htk:cap k (pathD d₀ A₀+2*pd 2 B₁):=
  ((path d₀ ha₁).mono (le_max_left ..)).add
   ((two_cap.mul (WeightCap.of_total (le_rfl:(pd 2 B₁).totalDegree≤_))).mono
    (by rw[zero_add];exact le_max_right ..))
 have htc:cap 1 TT:=WeightCap.var 3
 have hbt:cap b (B₁*TT+C₁):=((ht.mul htc).mono (by clear * - hb₁ hb hl₁ hl₃; omega)).add hC
 have hat:cap (b-1) (A₀*TT+B₁):=((ha₁.mul htc).mono (by clear * - hb₁ hb hl₁ hl₃ hk; omega)).add (ht.mono hb₁)
 apply weight_cancel hn
 apply weight_cancel hq
 rw[hX,weighed_singleton,weighed_singleton]
 let m:=b+(b-1)
 have hi:cap m (2*pathD d₀ B₁*(B₁*TT+C₁)-pathD d₀ C₁*(A₀*TT+B₁)
    + pd 2 C₁*(B₁*TT+C₁)+(pathD d₀ A₀+2*pd 2 B₁)*(C₁*TT)):=by
  unfold m
  exact(((((two_cap.mul (path d₀ ht)).mul hbt).mono (by omega)).sub
   ((path d₀ hC).mul hat)).add (((hC.pd 2).mul hbt).mono
    (by change b-1+b≤_;omega))).add ((htk.mul (hC.mul htc)).mono (by clear * - hb₁ hb hl₁ hl₃ hk; omega))
 exact((ha₁.mul hi).mono (by unfold m;clear * - hb h₁ h₂ hl₁ hl₂ hl₃; omega)).sub (((htk.mul ht).mul
  (hC.add (((two_cap.mul ht).mul htc).mono (by clear * - hb₁ hb hl₁ hl₃; omega)))).mono (by omega))
theorem cut_small [CharP E 2130706433]
  (ha:active A₀ 0) (hB:B₁.weightedTotalDegree Fin.val≤3)
  (he:Δ=B₁^2-A₀*C₁) (hl:Δ.degreeOf 2=1)
  (hA:A₀.totalDegree≤b-2) (hb₁:B₁.totalDegree≤b-1)
  (hC:cap b C₁) (hb:8≤b) (hn:A₀≠0) (hΔ:Δ≠0)
  (h₀:A₀=K₁*J) (h₁:J.totalDegree+3≤Q.totalDegree)
  (h₂:J.totalDegree+2≤(pd 2 Q).totalDegree)
  (h₃:Δ=P*(R*Q)) (h₄:pd 2 Δ=P*(R*pd 2 Q))
  (hc:Q*(K₁*N₁)=pathD d₀ Δ*(A₀*TT+B₁)-pd 2 Δ*(B₁*TT+C₁)-2*Δ*headRise d₀ A₀ B₁)
  (ha₀:WeightCap Fin.val 0 A₀) (hpr:WeightCap Fin.val 2 (P*R))
  (hf:(swift d₀ (2*A₀*(P*R)) (K₁*N₁)).Small Fin.val 3):
  (swift d₀ (2*J*(P*R)) N₁).Small (fun _=>1) (2*b-5) ∧
  (swift d₀ (2*J*(P*R)) N₁).Small Fin.val 3:=by
 have hn':K₁*J≠0:=by rwa[←h₀]
 have hk:=left_ne_zero_of_mul hn'
 have hj:=right_ne_zero_of_mul hn'
 have h₅:A₀.totalDegree=K₁.totalDegree+J.totalDegree:=by rw[h₀,totalDegree_mul_of_isDomain hk hj]
 rw[←mul_assoc] at h₃ h₄
 have hh:P*R*Q≠0:=by rwa[←h₃]
 have hq:=right_ne_zero_of_mul hh
 have hp:=left_ne_zero_of_mul hh
 have hh':P*R*pd 2 Q≠0:=by
  rw[←h₄];exact partial_drop (by omega) (by omega)
 have he₁:Δ.totalDegree=(P*R).totalDegree+Q.totalDegree:=by
  rw[h₃,totalDegree_mul_of_isDomain hp hq]
 have he₂:(pd 2 Δ).totalDegree=(P*R).totalDegree+(pd 2 Q).totalDegree:=by
  rw[h₄,totalDegree_mul_of_isDomain hp (right_ne_zero_of_mul hh')]
 have hval:Δ.totalDegree≤2*b-2:=by
  apply total_of_cap
  rw[he,sq]
  exact(((WeightCap.of_total hb₁).mul (WeightCap.of_total hb₁)).mono (by clear * - hb; omega)).sub
   (((WeightCap.of_total hA).mul hC).mono (by clear * - hb; omega))
 constructor
 · have hJ:=WeightCap.of_total (le_rfl:J.totalDegree≤_)
   have hP:=WeightCap.of_total (le_rfl:(P*R).totalDegree≤_)
   exact swift_small d₀ ((two_cap.mul hJ).mul hP)
    (lower_rate ha hB he hl hA hb₁ hC hb hk hq (by omega) (by clear * - h₂ h₅ he₁ he₂; omega) hc)
    (by omega) (by change 1≤_;clear * - hb; omega) (after_one 3)
 have hJ:WeightCap Fin.val 0 J:=by
  rw[h₀] at ha₀
  exact weight_cancel hk (ha₀.mono (Nat.zero_le _))
 have hV:WeightCap Fin.val (Fin.val (3:Coord)+3) (K₁*N₁):=by
  simpa only[swift,ite_true] using hf.velocity 3
 have htwo:WeightCap Fin.val 0 (2:MvPolynomial Coord E):=by
  simpa only[map_ofNat] using WeightCap.const (w:=Fin.val) (2:E)
 exact swift_small d₀ ((htwo.mul hJ).mul hpr)
  (weight_cancel hk (hV.mono (Nat.le_add_left _ _))) Dp Dp (after_index 3)
end ClearRate
structure Quick (d:Derivation ℤ E E) (H:MvPolynomial Coord E)
  (R V:MvPolynomial Coord E) (s t:ℕ):Prop where
 lower:active R 2
 first:(swift d R V).Small (fun _=>1) s
 second:(swift d R V).Small Fin.val t
 regular:∀x:Coord→E,eval x H=0→eval x (pd 3 H)≠0→eval x (pd 3 (pd 3 H))≠0→eval x R≠0
 contact:H∣pd 3 H*V+R*dr d 1 (after 3) H
set_option maxHeartbeats 3200000 in
theorem Flow.quick [CharP Φ 2130706433] [CharP E 2130706433]
  (hp:Banner.principal φ H) (hφ:Fractions φ.toRingHom) (hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2) (ha₀:pd 3 (pd 3 H)≠0)
  (hf:Flow φ d₀ D₀) (hz:D₀ z=0) (ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (hw:WeightCap Fin.val 6 H) (hb:H.totalDegree≤b) (hbl:8≤b) (hbh:b≤39)
  (hsmall:(middle H^2-pd 3 (pd 3 H)*rootPart H).degreeOf 2≤2):
  ∃R V s t,Quick d₀ H R V s t∧((s=3*b-5∧t=2)∨(s=2*b-5∧t=3)):=by
 let G:=pd 3 H
 let A:=pd 3 G
 let B:=middle H
 let C₀:=rootPart H
 let Δ:=B^2-A*C₀
 have he:Δ=G^2-A*(H+H):=by
  unfold Δ B A G C₀ rootPart middle
  ring
 have hh:φ H=0:=(hp _).mpr dvd_rfl
 have he':φ G^2=φ Δ:=by rw[he,map_sub,map_pow,map_mul,map_add,hh];ring
 have hg:G.degreeOf 3=1:=by
  have hl:=degree_if_partial ha₀
  have hu:=degreeOf_pderiv_le_sub_one 3 H
  unfold G;omega
 have hh':G=A*TT+B:=by unfold B A G middle;ring
 obtain⟨hA,hB,hC⟩:=quad_active hw (hb.trans (by omega))
 have hAn:φ A≠0:=low_ne hp hH (hA.weaken Dp) ha₀
 have hΔ:active Δ 2:=by
  rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
  exact kept_iff.mp ((kept_iff.mpr (mult_active hB hB)).sub
   (kept_iff.mpr (mult_active (hA.weaken Dp) hC)))
 have hn:Δ≠0:=fun h=>pow_ne_zero 2 hH (he'.trans (by rw[h,map_zero]))
 obtain⟨ha,hb',hc⟩:=quad_ranges hw Dp
 have hc':WeightCap Fin.val 6 Δ:=by
  rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
  exact(hb'.mul hb').sub (ha.mul hc)
 obtain⟨R,P,Q,U,V,hr,hf₁,hdq,hwp,hsq,htop,hu,hv⟩:=hf.priced_quotients hp hφ hH hd hg hH hz ht hs hA hAn hB
  (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' rfl
 let L:=2*A*(P*R)
 let F:=numerator d₀ A B R P U V
 have hΔ₀:Δ=P*R*Q:=by rw[hf₁,mul_assoc]
 have hn':P*R*Q≠0:=hΔ₀ ▸ hn
 have hn₁:=left_ne_zero_of_mul hn'
 have hn₂:=right_ne_zero_of_mul hn'
 have hl:active (P*R) 2:=(low_factor (by rwa[←hΔ₀]) hn').1
 have hL:active L 2:=mult_active (mult_active
  (kept_iff.mp (by simpa only[map_ofNat] using WeightCap.const (w:=mask (2:Coord)) (2:E)))
  (hA.weaken Dp)) hl
 have hdeg:1≤Δ.degreeOf 2:=by rw[hΔ₀,degreeOf_mul_eq hn₁ hn₂];omega
 have hV:φ F=φ L*D₀ (φ TT):=hf.velocity hA hAn hB hΔ he' hh' hH rfl hf₁ hu hv
 obtain⟨ha₁,hb₁,hc₁⟩:=quad_ranges (WeightCap.of_total hb) (show 2*1≤b by omega)
 have hwr:R.weightedTotalDegree Fin.val=0:=by
  obtain⟨D,hD⟩:=hr
  have hh:=univariate_degree hA
  change A.weightedTotalDegree _=0 at hh
  have hnA:A≠0:=ha₀
  change A=R*D at hD
  rw[hD] at hh hnA
  rw[weightedTotalDegree_mul _ _ _ (left_ne_zero_of_mul hnA) (right_ne_zero_of_mul hnA)] at hh
  omega
 by_cases hw₁:P.weightedTotalDegree Fin.val≤1
 · have hpr:WeightCap Fin.val 1 (P*R):=
    (show WeightCap Fin.val 1 P from Finset.sup_le_iff.mp hw₁).mul
     (show WeightCap Fin.val 0 R from Finset.sup_le_iff.mp hwr.le)
   refine⟨L,F,3*b-5,2,⟨hL,?_,?_,rapid_nonzero hf₁ he,rapid_contact hp hH hf hV⟩,Or.inl ⟨rfl,rfl⟩⟩
   · have h₀:Δ.totalDegree≤2*b-2:=by
      apply total_of_cap
      rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
      exact((hb₁.mul hb₁).mono (by change b-1+(b-1)≤_;clear * - hbl hbh; omega)).sub
       ((ha₁.mul hc₁).mono (by change b-2*1+b≤_;clear * - hbl hbh; omega))
     have hpr:(P*R).totalDegree≤2*b-3:=by
      rw[hΔ₀,totalDegree_mul_of_isDomain hn₁ hn₂] at h₀
      have hh:=degreeOf_le_totalDegree Q 2
      clear * - hbl hbh hdq h₀ hh; omega
     exact fast_size hf₁ hn hu hv ha₁ hb₁ hc₁ (WeightCap.of_total hpr)
      (by change 2*1≤b;omega) (by decide:1+0=1)
      (by change 2*b-3+(b-2*1)+0≤_;omega) (by change 1≤_;clear * - hbl hbh; omega)
      (by rw[weighed_singleton];exact hdeg.trans (degreeOf_le_totalDegree Δ 2)) (after_one 3)
   exact fast_size hf₁ hn hu hv ha hb' hc hpr Dp (by decide:(2:Coord).val+1=(3:Coord).val)
    Dp Dp (by have:=val_bound Δ;change 2≤_;omega) (after_index 3)
 have hd₁:Δ.degreeOf 2=1:=by
  change Δ.degreeOf 2≤2 at hsmall
  by_contra he₂
  exact hw₁ (Conic.quadratic_price hp hφ hH hd hg hf hz ht hs hA hAn hB
   (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' hf₁ hn htop hsq (by omega))
 have hpd:=hf.linear_case hp hφ hH hd hg hz ht hs hA hAn hB
  (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' hd₁
 obtain⟨J,K,N,hK,hN,hj,hj',hl'⟩:=
  ClearRate.shorten hA (show A≠0 from ha₀) (Finset.sup_le_iff.mpr hb') (show Δ=B^2-A*C₀ from rfl)
  hr hf₁ hn hΔ (Finset.sup_le_iff.mpr hc') hsq hdq hu hv hd₁ hpd (by omega)
 have hpr:WeightCap Fin.val 2 (P*R):=
  (show WeightCap Fin.val 2 P from Finset.sup_le_iff.mp hwp).mul
   (show WeightCap Fin.val 0 R from Finset.sup_le_iff.mp hwr.le)
 have hfast:(swift d₀ L F).Small Fin.val 3:=
  fast_size hf₁ hn hu hv ha hb' hc hpr Dp (by decide:(2:Coord).val+1=(3:Coord).val)
  Dp Dp (by have:=val_bound Δ;change 2≤_;omega) (after_index 3)
 let L':=2*J*(P*R)
 change A=K*J at hK
 have heL:L=K*L':=by unfold L L';rw[hK];ring
 have hnL:φ L≠0:=by
  have hhφ:φ (P*R)≠0:=low_ne hp hH hl hn₁
  have htwo:(2:Φ)≠0:=by
   rw[show(2:Φ)=(2:ℕ) by norm_num,Ne,CharP.cast_eq_zero_iff Φ 2130706433];decide
  unfold L;rw[map_mul,map_mul,map_ofNat]
  exact mul_ne_zero (mul_ne_zero htwo hAn) hhφ
 rw[heL,map_mul] at hnL
 have hv':φ N=φ L'*D₀ (φ TT):=by
  apply mul_left_cancel₀ (left_ne_zero_of_mul hnL)
  change F=K*N at hN
  rw[heL,hN,map_mul,map_mul,mul_assoc] at hV
  exact hV
 have hhL:active L' 2:=(low_factor (by rwa[←heL])
  (show K*L'≠0 from fun h=>hnL (by rw[←map_mul,h,map_zero]))).2
 have hx:=numerator_formula hf₁ hu hv
 rw[hN] at hx
 unfold F at hfast
 rw[hN] at hfast
 obtain⟨h₁,h₂⟩:=ClearRate.cut_small hA (Finset.sup_le_iff.mpr hb') (show Δ=B^2-A*C₀ from rfl) hd₁
  (total_of_cap ha₁) (total_of_cap hb₁) hc₁ hbl ha₀ hn hK hj hj' hf₁ hl' hx ha hpr hfast
 refine⟨L',N,2*b-5,3,⟨hhL,h₁,h₂,?_,rapid_contact hp hH hf hv'⟩,Or.inr ⟨rfl,rfl⟩⟩
 intro x hx₁ hx₂ hx₃
 have h:eval x L≠0:=rapid_nonzero hf₁ he x hx₁ hx₂ hx₃
 rw[heL,map_mul] at h
 exact right_ne_zero_of_mul h
end Aster71.Plane
end
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable {v:Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
variable {K:Type} [Field K] [Algebra K Φ]
variable {ι:Coord} {ν:Coord →₀ ℕ}
variable {d₀:Derivation ℤ E E} {D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable {G A₀ P₀ Q₀ Δ W:MvPolynomial Coord E}
open GCDMonoid
variable {A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁:MvPolynomial Coord E}
variable {D₁ L L':Derivation ℤ Φ Φ}
variable {G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀:Φ}
set_option maxHeartbeats 2500000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
local notation "SS" => (MvPolynomial.X 2 : MvPolynomial Coord E)
local notation "pd" => MvPolynomial.pderiv
variable {R:MvPolynomial Coord E}
variable {U₂ V₂ J₂:MvPolynomial Coord E}
theorem Flow.factored_quotients [CharP Φ 2130706433] [CharP E 2130706433]
  (hp:Banner.principal φ H) (hφ:Fractions φ.toRingHom) (hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2) (hg:G.degreeOf 3=1) (hg':φ G≠0)
  (hf:Flow φ d₀ D₀) (hz:D₀ z=0) (ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (ha:active A₀ 0) (ha':φ A₀≠0)
  (hb:active B₁ 2) (hb':B₁.weightedTotalDegree Fin.val≤3)
  (hΔ:active Δ 2) (hw:Δ.weightedTotalDegree Fin.val≤6)
  (h₁:(φ G)^2=φ Δ) (h₂:G=A₀*TT+B₁)
  (h₃:Δ=B₁^2-A₀*C₁):
  ∃R P Q U V:MvPolynomial Coord E,R∣A₀∧Δ=P*(R*Q) ∧
   0<Q.degreeOf 2∧P.weightedTotalDegree Fin.val≤2∧Squarefree P ∧
   P.degreeOf 2<(R*Q).degreeOf 2 ∧
   (∃W:MvPolynomial Coord E,active W 1∧W≠0∧P∣R*Q*W) ∧
   U*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ∧Q*V=pathD d₀ Δ*B₁-pd 2 Δ*C₁:=by
 obtain⟨W,hW,hnW,hsq⟩:=hf.clear_transport hp hφ hH hz ht hs ha hb hΔ hg' h₁ h₂
 have h₀:A₀≠0:=fun h=>ha' (by rw[h,map_zero])
 have hn:Δ≠0:=fun h=>pow_ne_zero 2 hg' (h₁.trans (by rw[h,map_zero]))
 obtain⟨R,P,Q,U,V,hr,hrel,he,hdiv,hu,hv⟩:=
  common_sheet (B₁:=B₁) (C₁:=C₁) (W:=W) (F₁:=pd 2 Δ) (L₁:=pathD d₀ Δ) h₀
   (by rwa[←h₃]) (by rwa[←h₃])
 rw[←h₃] at he
 have htop:P.degreeOf 2<(R*Q).degreeOf 2:=hf.half hp hφ hH hz ht hs hg'
  (by rwa[he]) hW hnW (h₁.trans (congrArg φ he.symm)) (quadratic_out hp hd hg) hdiv
 have hn':P*(R*Q)≠0:=he.symm ▸ hn
 have hrq:=right_ne_zero_of_mul hn'
 have hu':U*(R*Q)=transportD d₀ A₀ B₁ (P*(R*Q)):=by rw[he,transportD_apply,hu]
 have hs':=radical_velocity (left_ne_zero_of_mul hn') hrq hrel hu'
 have hw':=hf.slope_price hp hφ hH hd hg hz ht hs ha ha' hb hb' hΔ hw h₁ h₂ he.symm hn htop hs'
 refine⟨R,P,Q,U,V,hr,he.symm,?_,hw',hs',htop,⟨W,hW,hnW,hdiv⟩,hu,hv⟩
 have hz':R.degreeOf 2=0:=by
  obtain⟨T,hT⟩:=hr
  have hh:=low_two (ha.weaken Dp)
  rw[hT] at hh h₀
  rw[degreeOf_mul_eq (left_ne_zero_of_mul h₀) (right_ne_zero_of_mul h₀)] at hh
  omega
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hrq) (right_ne_zero_of_mul hrq),hz'] at htop
 omega
namespace ClearRate
variable {F J K₁ N₁ L₂ C₀ Y₀ Z₀:MvPolynomial Coord E}
local notation "cap" => WeightCap (fun _ : Coord => 1)
local notation "dd" => MvPolynomial.pderiv (2 : Coord)
theorem short_square (ha:active A₀ 0)
  (he:Δ=B₁^2-A₀*C₁)
  (hs:A₀∣Δ*L₂^2)
  (hc:Q*N₁=pathD d₀ Δ*(A₀*TT+B₁)-dd Δ*(B₁*TT+C₁)-2*Δ*headRise d₀ A₀ B₁):
  A₀∣(Q*N₁*L₂)^2:=by
 have hs':A₀∣(B₁*L₂)^2:=by
  rw[mul_pow,show B₁^2=Δ+A₀*C₁ by rw[he];ring,add_mul]
  exact dvd_add hs (dvd_mul_of_dvd_left (dvd_mul_right ..) _)
 have hd':dd Δ=2*B₁*dd B₁-A₀*dd C₁:=by
  rw[he,map_sub,pderiv_mul,Derivation.leibniz_pow,ha.silent (show(0:Coord)<2 by decide)]
  simp[smul_eq_mul,mul_assoc]
 let x:=pathD d₀ Δ-2*dd B₁*(B₁*TT+C₁)-2*B₁*headRise d₀ A₀ B₁
 let y:=pathD d₀ Δ*TT+dd C₁*(B₁*TT+C₁)+2*C₁*headRise d₀ A₀ B₁
 have hf:Q*N₁=B₁*x+A₀*y:=by
  rw[hc,hd']
  unfold x y
  generalize pathD d₀ Δ=T
  rw[he]
  ring
 rw[hf,show(B₁*x+A₀*y)*L₂=B₁*L₂*x+A₀*(y*L₂) by ring,add_sq,mul_pow (B₁*L₂)]
 exact dvd_add (dvd_add (dvd_mul_of_dvd_left hs' _)
  (dvd_mul_of_dvd_right (dvd_mul_right ..) _)) (dvd_pow (dvd_mul_right ..) Dp)
theorem clear_square (ha:A₀≠0)
  (hA:A₀=U₂*J) (hQ:Q=U₂*Q₀) (hg:IsRelPrime J Q₀)
  (hs:A₀∣(Q*N₁*L₂)^2):
  A₀∣(N₁*(U₂*L₂))^2:=by
 have hu:=left_ne_zero_of_mul (hA ▸ ha:U₂*J≠0)
 rw[hA,hQ,show(U₂*Q₀*N₁*L₂)^2=U₂*(Q₀*(Q₀*(U₂*(N₁*L₂)^2))) by ring] at hs
 have hh:=hg.dvd_of_dvd_mul_left (hg.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hu).mp hs))
 rw[hA,show(N₁*(U₂*L₂))^2=U₂*(U₂*(N₁*L₂)^2) by ring]
 exact mul_dvd_mul_left _ hh
theorem extract_square (ha:A₀≠0) (hl:L₂≠0)
  (hs:A₀∣(N₁*L₂)^2):
  ∃K J V,A₀=K*J∧N₁=K*V∧A₀.totalDegree≤2*K.totalDegree+2*L₂.totalDegree:=by
 obtain⟨K,J,V,hK,hV,hr⟩:=peel A₀ N₁
 rw[hK,hV,show(K*V*L₂)^2=K*(V*(V*(K*(L₂*L₂)))) by ring] at hs
 rw[hK] at ha
 have hk:=left_ne_zero_of_mul ha
 have hh:=hr.dvd_of_dvd_mul_left (hr.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hk).mp hs))
 have hh':J.totalDegree≤(K*(L₂*L₂)).totalDegree:=by
  obtain⟨T,hT⟩:=hh
  have hn:J*T≠0:=by rw[←hT];exact mul_ne_zero hk (mul_ne_zero hl hl)
  rw[hT,totalDegree_mul_of_isDomain (right_ne_zero_of_mul ha) (right_ne_zero_of_mul hn)]
  omega
 rw[totalDegree_mul_of_isDomain hk (mul_ne_zero hl hl),totalDegree_mul_of_isDomain hl hl] at hh'
 exact⟨K,J,V,hK,hV,by rw[hK,totalDegree_mul_of_isDomain hk (right_ne_zero_of_mul ha)];clear * - hh'; omega⟩
theorem axis_drop [CharP E 2130706433] (hn:F≠0) (ht:0<F.degreeOf 2)
  (hc:F.degreeOf 2<2130706433):(dd F).degreeOf 2+1=F.degreeOf 2:=by
 have hu:=degreeOf_pderiv_le_sub_one 2 F
 obtain⟨m,hm,he⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun x=>x 2)
 have hi:F.degreeOf 2=m 2:=(degreeOf_eq_sup ..).trans he
 have hj:Finsupp.single 2 1≤ m:=Finsupp.single_le_iff.mpr (by omega)
 obtain⟨ν,rfl⟩:=exists_add_of_le hj
 rw[add_comm] at hm
 simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hi
 have hν:ν∈(dd F).support:=by
  rw[MvPolynomial.mem_support_iff,coeff_pderiv]
  refine mul_ne_zero (mem_support_iff.mp hm) ?_
  rw[←Nat.cast_add_one,Ne,CharP.cast_eq_zero_iff E 2130706433]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
 have h₁:=le_degreeOf_of_mem_support 2 hν
 omega
theorem pair_cubic [CharP E 2130706433] (hp:DoubleCut.topPair H=3)
  (hw:WeightCap Fin.val 6 H) (ha:pd 3 (pd 3 H)≠0):
  dd (dd (dd (rootPart H)))≠0:=by
 have hd:H.degreeOf 2=3:=by
  have hn:H≠0:=fun h=>ha (by rw[h,map_zero,map_zero])
  obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
   (fun y=>Finsupp.weight DoubleCut.tag y)
  have hm:Finsupp.weight DoubleCut.tag x=3:=he.symm.trans hp
  rw[DoubleCut.tag_eq] at hm
  have hq:=hw x hx
  change Contact.ord x≤6 at hq
  rw[Contact.ord_eq] at hq
  have:=le_degreeOf_of_mem_support 2 hx
  have h₁:=(val_bound H).trans (Finset.sup_le_iff.mpr hw)
  clear * - hm hq this h₁; omega
 have hn:H≠0:=fun h=>ha (by rw[h,map_zero,map_zero])
 have h₁:=axis_drop hn (by omega) (by omega)
 have hn₁:dd H≠0:=partial_drop (by omega) (by omega)
 have h₂:=axis_drop hn₁ (by omega) (by omega)
 have hn₂:dd (dd H)≠0:=partial_drop (by omega) (by omega)
 have hn₃:dd (dd (dd H))≠0:=partial_drop (by omega) (by omega)
 obtain⟨hA,hB,_⟩:=quad_ranges hw Dp
 have hz:dd (pd 3 (pd 3 H))=0:=pderiv_eq_zero_of_degreeOf_eq_zero
  (by have hv:2*(pd 3 (pd 3 H)).degreeOf 2≤0:=(val_bound _).trans (Finset.sup_le_iff.mpr hA);omega)
 have hm:dd (dd (middle H))=0:=by
  have hv:2*(middle H).degreeOf 2≤3:=(val_bound _).trans (Finset.sup_le_iff.mpr hB)
  exact pderiv_eq_zero_of_degreeOf_eq_zero (by have:=degreeOf_pderiv_le_sub_one 2 (middle H);omega)
 have ht:dd TT=0:=by simp
 simp only[rootPart,map_sub,map_add,pderiv_mul,hz,hm,ht,map_zero,mul_zero,zero_mul,
  zero_add,add_zero,sub_zero]
 rw[←two_mul]
 exact mul_ne_zero two hn₃
theorem tip_product (hu:dd U₂=0) (h₁:dd (dd Y₀)=0) (h₂:dd (dd Z₀)=0):
  dd (dd (dd (U₂*(Y₀*Y₀*Z₀))))=6*U₂*dd Y₀*dd Y₀*dd Z₀:=by
 simp only[pderiv_mul,map_add,hu,h₁,h₂,map_zero,zero_mul,mul_zero,zero_add,add_zero]
 ring
theorem tip_silent (hu:dd U₂=0):
  dd (dd (dd (U₂*F)))=U₂*dd (dd (dd F)):=by
 simp only[pderiv_mul,map_add,hu,map_zero,zero_mul,zero_add]
theorem third_disc (ha:active A₀ 0) (hb:B₁.weightedTotalDegree Fin.val≤3)
  (he:Δ=B₁^2-A₀*C₁):
  dd (dd (dd Δ))= -(A₀*dd (dd (dd C₁))):=by
 have hB:dd (dd B₁)=0:=pderiv_eq_zero_of_degreeOf_eq_zero
  (by have:=val_bound B₁;have:=degreeOf_pderiv_le_sub_one 2 B₁;omega)
 have hA:=ha.silent (show(0:Coord)<2 by decide)
 rw[he,sq,map_sub,map_sub,map_sub,tip_silent hA]
 simp only[pderiv_mul,map_add,hB,map_zero,zero_mul,mul_zero,zero_add,add_zero,zero_sub]
theorem step_down (hn:dd F≠0):(dd F).totalDegree+1≤F.totalDegree:=by
 obtain⟨x,hx,he⟩:=(dd F).support.exists_mem_eq_sup (support_nonempty.mpr hn) Finsupp.degree
 have hy:=mem_support_iff.mp hx
 rw[coeff_pderiv] at hy
 have hz:=le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hy))
 change Finsupp.degree (x+Finsupp.single (2:Coord) 1)≤F.totalDegree at hz
 rw[map_add Finsupp.degree,Finsupp.degree_single] at hz
 exact(Nat.add_le_add_right he.le 1).trans hz
theorem third_pack [CharP E 2130706433] (ha:A₀≠0) (ha':active A₀ 0)
  (hu:U₂∣A₀) (hr:R∣A₀) (he:Δ=P*(R*Q)) (hn:Δ≠0)
  (hQ:Q=U₂*Q₀) (hP:P.degreeOf 2<(R*Q).degreeOf 2)
  (hδ:Δ.degreeOf 2≤3) (ht:dd (dd (dd Δ))≠0)
  (hv:A₀∣dd (dd (dd Δ))) (hw:active W 1) (hw':W≠0) (hd:P∣R*Q*W):
  ∃L₂,L₂≠0∧A₀∣Δ*L₂^2∧(U₂*L₂).totalDegree+2≤Q.totalDegree ∧
   (P*R).totalDegree+(U₂*L₂).totalDegree+1≤(dd (dd (dd Δ))).totalDegree+Q.totalDegree:=by
 have hh:P*(R*Q)≠0:=by rwa[←he]
 have hp:=left_ne_zero_of_mul hh
 have hrq:=right_ne_zero_of_mul hh
 have hr':=left_ne_zero_of_mul hrq
 have hq:=right_ne_zero_of_mul hrq
 have hq':U₂*Q₀≠0:=by rwa[←hQ]
 have hu':=left_ne_zero_of_mul hq'
 have hq₀:=right_ne_zero_of_mul hq'
 have h₀:R.degreeOf 2=0:=low_dvd ha' ha hr _ Dp
 have h₁:U₂.degreeOf 2=0:=low_dvd ha' ha hu _ Dp
 rw[he,degreeOf_mul_eq hp hrq,degreeOf_mul_eq hr' hq,h₀] at hδ
 rw[degreeOf_mul_eq hr' hq,h₀] at hP
 have hU:=pderiv_eq_zero_of_degreeOf_eq_zero h₁
 have hR:=pderiv_eq_zero_of_degreeOf_eq_zero h₀
 have hqt:Q.totalDegree=U₂.totalDegree+Q₀.totalDegree:=by
  rw[hQ,totalDegree_mul_of_isDomain hu' hq₀]
 by_cases h:P.degreeOf 2=0
 · have hx:=pderiv_eq_zero_of_degreeOf_eq_zero h
   have hs:dd (dd (dd Δ))=P*R*(U₂*dd (dd (dd Q₀))):=by
    rw[he,hQ,tip_silent hx,tip_silent hR,tip_silent hU,mul_assoc]
   rw[hs] at ht
   have hq₃:=right_ne_zero_of_mul ht
   have h₃:=right_ne_zero_of_mul hq₃
   have h₂:dd (dd Q₀)≠0:=fun hz=>h₃ (by rw[hz,map_zero])
   have h₁':dd Q₀≠0:=fun hz=>h₂ (by rw[hz,map_zero])
   refine⟨dd (dd (dd Q₀)),h₃,hv.trans ⟨Q₀*dd (dd (dd Q₀)),?_⟩,?_,?_⟩
   · rw[hs,he,hQ];ring
   · rw[totalDegree_mul_of_isDomain hu' h₃]
     have:=step_down h₃
     have:=step_down h₂
     have:=step_down h₁'
     omega
   rw[hs,totalDegree_mul_of_isDomain (left_ne_zero_of_mul ht) hq₃]
   have:=degreeOf_le_totalDegree Q 2
   clear * - hP hδ hqt h this; omega
 obtain⟨Y₀,C₀,Z₀,hy,hz,hco⟩:=peel P Q₀
 have hpy:Y₀*C₀≠0:=by rwa[←hy]
 have hqz:Y₀*Z₀≠0:=by rwa[←hz]
 have hy':=left_ne_zero_of_mul hpy
 have hc':=right_ne_zero_of_mul hpy
 have hz':=right_ne_zero_of_mul hqz
 have hdiv:C₀∣R*U₂*W:=by
  rw[hy,hQ,hz,show R*(U₂*(Y₀*Z₀))*W=Y₀*(Z₀*(R*U₂*W)) by ring] at hd
  exact hco.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hy').mp hd)
 have hc:C₀.degreeOf 2=0:=by
  obtain⟨T,hT⟩:=hdiv
  have hmul:=mul_ne_zero (mul_ne_zero hr' hu') hw'
  rw[hT] at hmul
  have hs:(R*U₂*W).degreeOf 2=0:=by
   rw[degreeOf_mul_eq (mul_ne_zero hr' hu') hw',degreeOf_mul_eq hr' hu',h₀,h₁,low_two hw]
  rw[hT,degreeOf_mul_eq hc' (right_ne_zero_of_mul hmul)] at hs
  omega
 have hyp:P.degreeOf 2=Y₀.degreeOf 2:=by rw[hy,degreeOf_mul_eq hy' hc',hc,add_zero]
 have hzq:Q.degreeOf 2=Y₀.degreeOf 2+Z₀.degreeOf 2:=by
  rw[hQ,degreeOf_mul_eq hu' hq₀,h₁,zero_add,hz,degreeOf_mul_eq hy' hz']
 have hY:dd (dd Y₀)=0:=pderiv_eq_zero_of_degreeOf_eq_zero
  (by have:=degreeOf_pderiv_le_sub_one 2 Y₀;clear * - hP hδ hyp hzq this; omega)
 have hZ:dd (dd Z₀)=0:=pderiv_eq_zero_of_degreeOf_eq_zero
  (by have:=degreeOf_pderiv_le_sub_one 2 Z₀;clear * - hP hδ h hyp hzq this; omega)
 have hx:dd (C₀*R*U₂)=0:=by
  rw[pderiv_mul,pderiv_mul,hR,hU,pderiv_eq_zero_of_degreeOf_eq_zero hc]
  ring
 have hs:dd (dd (dd Δ))=6*(C₀*R*U₂)*dd Y₀*dd Y₀*dd Z₀:=by
  rw[show Δ=C₀*R*U₂*(Y₀*Y₀*Z₀) by rw[he,hy,hQ,hz];ring,tip_product hx hY hZ]
 let L₂:=6*dd Y₀*dd Z₀
 have hmul:(P*R)*(U₂*L₂)*dd Y₀=dd (dd (dd Δ))*Y₀:=by
  rw[hy,hs];unfold L₂;ring
 have hne:(P*R)*(U₂*L₂)*dd Y₀≠0:=by rw[hmul];exact mul_ne_zero ht hy'
 have hl:=right_ne_zero_of_mul (left_ne_zero_of_mul hne)
 have hnL:=right_ne_zero_of_mul hl
 refine⟨L₂,hnL,hv.trans ⟨6*Y₀*Y₀*Z₀*dd Z₀,?_⟩,?_,?_⟩
 · rw[hs,he,hQ,hy,hz];unfold L₂;ring
 · have hsix:(6:MvPolynomial Coord E).totalDegree≤0:=
    total_of_cap (by simpa only[map_ofNat] using WeightCap.const (w:=fun _:Coord=>1) (6:E))
   have hL:=totalDegree_mul (6*dd Y₀) (dd Z₀)
   have hL':=totalDegree_mul (6:MvPolynomial Coord E) (dd Y₀)
   have:=step_down (right_ne_zero_of_mul hne)
   have:=step_down (right_ne_zero_of_mul (show 6*dd Y₀*dd Z₀≠0 from hnL))
   rw[totalDegree_mul_of_isDomain hu' hnL,hqt,hz,totalDegree_mul_of_isDomain hy' hz']
   unfold L₂
   omega
 have hdeg:=congrArg MvPolynomial.totalDegree hmul
 rw[totalDegree_mul_of_isDomain (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),
  totalDegree_mul_of_isDomain (mul_ne_zero hp hr') hl,totalDegree_mul_of_isDomain ht hy'] at hdeg
 rw[hz,totalDegree_mul_of_isDomain hy' hz'] at hqt
 have:=degreeOf_le_totalDegree Z₀ 2
 clear * - hP hδ hqt hyp hzq hdeg this; omega
end ClearRate
set_option maxHeartbeats 4400000 in
theorem Flow.cubic [CharP Φ 2130706433] [CharP E 2130706433]
  (hp:Banner.principal φ H) (hφ:Fractions φ.toRingHom) (hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2) (ha₀:pd 3 (pd 3 H)≠0)
  (hf:Flow φ d₀ D₀) (hz:D₀ z=0) (ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (hw:WeightCap Fin.val 6 H) (hb:H.totalDegree≤b) (hbl:8≤b) (hbh:b≤39)
  (h12:12≤b) (hpair:DoubleCut.topPair H=3):
  ∃R V,Quick d₀ H R V (3*b-10) 3:=by
 let G:=pd 3 H
 let A:=pd 3 G
 let B:=middle H
 let C₀:=rootPart H
 let Δ:=B^2-A*C₀
 have he:Δ=G^2-A*(H+H):=by
  unfold Δ B A G C₀ rootPart middle
  ring
 have hh:φ H=0:=(hp _).mpr dvd_rfl
 have he':φ G^2=φ Δ:=by rw[he,map_sub,map_pow,map_mul,map_add,hh];ring
 have hg:G.degreeOf 3=1:=by
  have hl:=degree_if_partial ha₀
  have hu:=degreeOf_pderiv_le_sub_one 3 H
  unfold G;omega
 have hh':G=A*TT+B:=by unfold B A G middle;ring
 obtain⟨hA,hB,hC⟩:=quad_active hw (hb.trans (by omega))
 have hAn:φ A≠0:=low_ne hp hH (hA.weaken Dp) ha₀
 have hΔ:active Δ 2:=by
  rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
  exact kept_iff.mp ((kept_iff.mpr (mult_active hB hB)).sub
   (kept_iff.mpr (mult_active (hA.weaken Dp) hC)))
 have hn:Δ≠0:=fun h=>pow_ne_zero 2 hH (he'.trans (by rw[h,map_zero]))
 obtain⟨ha,hb',hc⟩:=quad_ranges hw Dp
 have hc':WeightCap Fin.val 6 Δ:=by
  rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
  exact(hb'.mul hb').sub (ha.mul hc)
 obtain⟨R,P,Q,U,V,hr,hf₁,hdq,hwp,hsq,htop,hwitness,hu,hv⟩:=hf.factored_quotients hp hφ hH hd hg hH hz ht hs hA hAn hB
  (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' rfl
 let L:=2*A*(P*R)
 let F:=numerator d₀ A B R P U V
 have hΔ₀:Δ=P*R*Q:=by rw[hf₁,mul_assoc]
 have hn':P*R*Q≠0:=hΔ₀ ▸ hn
 have hn₁:=left_ne_zero_of_mul hn'
 have hn₂:=right_ne_zero_of_mul hn'
 have hl:active (P*R) 2:=(low_factor (by rwa[←hΔ₀]) hn').1
 have hL:active L 2:=mult_active (mult_active
  (kept_iff.mp (by simpa only[map_ofNat] using WeightCap.const (w:=mask (2:Coord)) (2:E)))
  (hA.weaken Dp)) hl
 have hdeg:1≤Δ.degreeOf 2:=by rw[hΔ₀,degreeOf_mul_eq hn₁ hn₂];omega
 have hV:φ F=φ L*D₀ (φ TT):=hf.velocity hA hAn hB hΔ he' hh' hH rfl hf₁ hu hv
 obtain⟨ha₁,hb₁,hc₁⟩:=quad_ranges (WeightCap.of_total hb) (show 2*1≤b by omega)
 have hwr:R.weightedTotalDegree Fin.val=0:=by
  obtain⟨D,hD⟩:=hr
  have hh:=univariate_degree hA
  change A.weightedTotalDegree _=0 at hh
  have hnA:A≠0:=ha₀
  change A=R*D at hD
  rw[hD] at hh hnA
  rw[weightedTotalDegree_mul _ _ _ (left_ne_zero_of_mul hnA) (right_ne_zero_of_mul hnA)] at hh
  omega
 have hpr:WeightCap Fin.val 2 (P*R):=
  (show WeightCap Fin.val 2 P from Finset.sup_le_iff.mp hwp).mul
   (show WeightCap Fin.val 0 R from Finset.sup_le_iff.mp hwr.le)
 have hfast:(swift d₀ L F).Small Fin.val 3:=
  fast_size hf₁ hn hu hv ha hb' hc hpr Dp (by decide:(2:Coord).val+1=(3:Coord).val)
  Dp Dp (by have:=val_bound Δ;change 2≤_;omega) (after_index 3)
 have hnA:A≠0:=ha₀
 have hx:=numerator_formula hf₁ hu hv
 have hd₀:Δ.totalDegree≤2*b-2:=by
  apply total_of_cap
  rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
  exact((hb₁.mul hb₁).mono (by change b-1+(b-1)≤_;clear * - hbl hbh h12; omega)).sub
   ((ha₁.mul hc₁).mono (by change b-2*1+b≤_;clear * - hbl hbh h12; omega))
 have hd₁:A.totalDegree≤b-2:=total_of_cap ha₁
 have ht:=ClearRate.third_disc hA (Finset.sup_le_iff.mpr hb') (show Δ=B^2-A*C₀ from rfl)
 have htip:pd 2 (pd 2 (pd 2 C₀))≠0:=ClearRate.pair_cubic hpair hw ha₀
 have ht':pd 2 (pd 2 (pd 2 Δ))≠0:=by rw[ht];exact neg_ne_zero.mpr (mul_ne_zero hnA htip)
 have hv':A∣pd 2 (pd 2 (pd 2 Δ)):=by rw[ht];exact dvd_neg.mpr (dvd_mul_right ..)
 have htd:(pd 2 (pd 2 (pd 2 Δ))).totalDegree≤A.totalDegree+(b-3):=by
  rw[ht,totalDegree_neg,totalDegree_mul_of_isDomain hnA htip]
  have hx:(pd 2 (pd 2 (pd 2 C₀))).totalDegree≤b-3:=
   total_of_cap (by simpa only[Nat.sub_sub] using (((hc₁.pd 2).pd 2).pd 2))
  omega
 obtain⟨U₀,A',Q',hx₀,hq₀,hrel⟩:=peel A Q
 obtain⟨W,hw₀,hw₁,hw₂⟩:=hwitness
 obtain⟨L₂,hL₂,hdiv,hdeg₂,hbound⟩:=ClearRate.third_pack hnA hA ⟨A',hx₀⟩ hr hf₁ hn
  hq₀ htop (by have:=(val_bound Δ).trans (show Δ.weightedTotalDegree Fin.val≤6 from Finset.sup_le_iff.mpr hc');omega)
  ht' hv' hw₀ hw₁ hw₂
 have hs₀:=ClearRate.short_square hA (show Δ=B^2-A*C₀ from rfl) hdiv hx
 have hs₁:=ClearRate.clear_square hnA hx₀ hq₀ hrel hs₀
 obtain⟨K,J,N,hK,hN,hcut⟩:=ClearRate.extract_square hnA
  (mul_ne_zero (left_ne_zero_of_mul (show U₀*A'≠0 by rwa[←hx₀])) hL₂) hs₁
 have hnK:K*J≠0:=by rwa[←hK]
 have hk:=left_ne_zero_of_mul hnK
 have hj:=right_ne_zero_of_mul hnK
 have htotal:A.totalDegree=K.totalDegree+J.totalDegree:=by rw[hK,totalDegree_mul_of_isDomain hk hj]
 have hal:(P*R).totalDegree+Q.totalDegree≤2*b-2:=by
  rwa[hΔ₀,totalDegree_mul_of_isDomain hn₁ hn₂] at hd₀
 have htarget:(P*R).totalDegree+(b-2)≤K.totalDegree+(3*b-10):=by clear * - hbl hbh h12 htd hdeg₂ hbound hcut htotal hal; omega
 have hspeed:(swift d₀ L F).Small (fun _=>1) (K.totalDegree+(3*b-10)):=
  fast_size hf₁ hn hu hv ha₁ hb₁ hc₁ (WeightCap.of_total le_rfl)
   (by change 2*1≤b;omega) (by decide:1+0=1)
   (by change (P*R).totalDegree+(b-2*1)+0≤_;omega) (by change 1≤_;clear * - hbl hbh h12 htarget; omega)
   (by rw[weighed_singleton];exact hdeg.trans (degreeOf_le_totalDegree Δ 2)) (after_one 3)
 let L':=2*J*(P*R)
 change A=K*J at hK
 have heL:L=K*L':=by unfold L L';rw[hK];ring
 have hnL:φ L≠0:=by
  have hhφ:φ (P*R)≠0:=low_ne hp hH hl hn₁
  have htwo:(2:Φ)≠0:=by
   rw[show(2:Φ)=(2:ℕ) by norm_num,Ne,CharP.cast_eq_zero_iff Φ 2130706433];decide
  unfold L;rw[map_mul,map_mul,map_ofNat]
  exact mul_ne_zero (mul_ne_zero htwo hAn) hhφ
 rw[heL,map_mul] at hnL
 have hvel:φ N=φ L'*D₀ (φ TT):=by
  apply mul_left_cancel₀ (left_ne_zero_of_mul hnL)
  change F=K*N at hN
  rw[heL,hN,map_mul,map_mul,mul_assoc] at hV
  exact hV
 have hhL:active L' 2:=(low_factor (by rwa[←heL])
  (show K*L'≠0 from fun h=>hnL (by rw[←map_mul,h,map_zero]))).2
 change F=K*N at hN
 rw[hN] at hspeed hfast
 refine⟨L',N,hhL,?_,?_,?_,rapid_contact hp hH hf hvel⟩
 · have hh:WeightCap (fun _:Coord=>1) (1+(K.totalDegree+(3*b-10))) (K*N):=by
    simpa only[swift,ite_true] using hspeed.velocity 3
   apply swift_small d₀ ((ClearRate.two_cap.mul (WeightCap.of_total (le_refl J.totalDegree))).mul
    (WeightCap.of_total (le_refl (P*R).totalDegree))) _ _ _ (after_one 3)
   · apply weight_cancel hk
     rw[weighed_singleton]
     exact hh.mono (by change 1+(K.totalDegree+(3*b-10))≤K.totalDegree+(1+(3*b-10));clear * -; omega)
   · clear * - hd₁ htotal htarget; omega
   change 1≤_
   clear * - hbl hbh h12; omega
 · have hJ:WeightCap Fin.val 0 J:=by
    change WeightCap Fin.val 0 A at ha
    rw[hK] at ha
    exact weight_cancel hk (ha.mono (Nat.zero_le _))
   have hV:WeightCap Fin.val (Fin.val (3:Coord)+3) (K*N):=by
    simpa only[swift,ite_true] using hfast.velocity 3
   have htwo:WeightCap Fin.val 0 (2:MvPolynomial Coord E):=by
    simpa only[map_ofNat] using WeightCap.const (w:=Fin.val) (2:E)
   exact swift_small d₀ ((htwo.mul hJ).mul hpr)
    (weight_cancel hk (hV.mono (Nat.le_add_left _ _))) Dp Dp (after_index 3)
 intro x hx₁ hx₂ hx₃
 have h:eval x L≠0:=rapid_nonzero hf₁ he x hx₁ hx₂ hx₃
 rw[heL,map_mul] at h
 exact right_ne_zero_of_mul h
theorem Flow.cubicLow [CharP Φ 2130706433] [CharP E 2130706433]
  (hp:Banner.principal φ H) (hφ:Fractions φ.toRingHom) (hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2) (ha₀:pd 3 (pd 3 H)≠0)
  (hf:Flow φ d₀ D₀) (hz:D₀ z=0) (ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (hw:WeightCap Fin.val 6 H) (hb:H.totalDegree≤b) (hbl:8≤b) (hbh:b≤39)
  (h12:9≤b) (hpair:DoubleCut.topPair H=3):
  ∃R V,Quick d₀ H R V (3*b-9) 3:=by
 let G:=pd 3 H
 let A:=pd 3 G
 let B:=middle H
 let C₀:=rootPart H
 let Δ:=B^2-A*C₀
 have he:Δ=G^2-A*(H+H):=by
  unfold Δ B A G C₀ rootPart middle
  ring
 have hh:φ H=0:=(hp _).mpr dvd_rfl
 have he':φ G^2=φ Δ:=by rw[he,map_sub,map_pow,map_mul,map_add,hh];ring
 have hg:G.degreeOf 3=1:=by
  have hl:=degree_if_partial ha₀
  have hu:=degreeOf_pderiv_le_sub_one 3 H
  unfold G;omega
 have hh':G=A*TT+B:=by unfold B A G middle;ring
 obtain⟨hA,hB,hC⟩:=quad_active hw (hb.trans (by omega))
 have hAn:φ A≠0:=low_ne hp hH (hA.weaken Dp) ha₀
 have hΔ:active Δ 2:=by
  rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
  exact kept_iff.mp ((kept_iff.mpr (mult_active hB hB)).sub
   (kept_iff.mpr (mult_active (hA.weaken Dp) hC)))
 have hn:Δ≠0:=fun h=>pow_ne_zero 2 hH (he'.trans (by rw[h,map_zero]))
 obtain⟨ha,hb',hc⟩:=quad_ranges hw Dp
 have hc':WeightCap Fin.val 6 Δ:=by
  rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
  exact(hb'.mul hb').sub (ha.mul hc)
 obtain⟨R,P,Q,U,V,hr,hf₁,hdq,hwp,hsq,htop,hwitness,hu,hv⟩:=hf.factored_quotients hp hφ hH hd hg hH hz ht hs hA hAn hB
  (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' rfl
 let L:=2*A*(P*R)
 let F:=numerator d₀ A B R P U V
 have hΔ₀:Δ=P*R*Q:=by rw[hf₁,mul_assoc]
 have hn':P*R*Q≠0:=hΔ₀ ▸ hn
 have hn₁:=left_ne_zero_of_mul hn'
 have hn₂:=right_ne_zero_of_mul hn'
 have hl:active (P*R) 2:=(low_factor (by rwa[←hΔ₀]) hn').1
 have hL:active L 2:=mult_active (mult_active
  (kept_iff.mp (by simpa only[map_ofNat] using WeightCap.const (w:=mask (2:Coord)) (2:E)))
  (hA.weaken Dp)) hl
 have hdeg:1≤Δ.degreeOf 2:=by rw[hΔ₀,degreeOf_mul_eq hn₁ hn₂];omega
 have hV:φ F=φ L*D₀ (φ TT):=hf.velocity hA hAn hB hΔ he' hh' hH rfl hf₁ hu hv
 obtain⟨ha₁,hb₁,hc₁⟩:=quad_ranges (WeightCap.of_total hb) (show 2*1≤b by omega)
 have hwr:R.weightedTotalDegree Fin.val=0:=by
  obtain⟨D,hD⟩:=hr
  have hh:=univariate_degree hA
  change A.weightedTotalDegree _=0 at hh
  have hnA:A≠0:=ha₀
  change A=R*D at hD
  rw[hD] at hh hnA
  rw[weightedTotalDegree_mul _ _ _ (left_ne_zero_of_mul hnA) (right_ne_zero_of_mul hnA)] at hh
  omega
 have hpr:WeightCap Fin.val 2 (P*R):=
  (show WeightCap Fin.val 2 P from Finset.sup_le_iff.mp hwp).mul
   (show WeightCap Fin.val 0 R from Finset.sup_le_iff.mp hwr.le)
 have hfast:(swift d₀ L F).Small Fin.val 3:=
  fast_size hf₁ hn hu hv ha hb' hc hpr Dp (by decide:(2:Coord).val+1=(3:Coord).val)
  Dp Dp (by have:=val_bound Δ;change 2≤_;omega) (after_index 3)
 have hnA:A≠0:=ha₀
 have hx:=numerator_formula hf₁ hu hv
 have hd₀:Δ.totalDegree≤2*b-2:=by
  apply total_of_cap
  rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
  exact((hb₁.mul hb₁).mono (by change b-1+(b-1)≤_;clear * - hbl hbh h12; omega)).sub
   ((ha₁.mul hc₁).mono (by change b-2*1+b≤_;clear * - hbl hbh h12; omega))
 have hd₁:A.totalDegree≤b-2:=total_of_cap ha₁
 have ht:=ClearRate.third_disc hA (Finset.sup_le_iff.mpr hb') (show Δ=B^2-A*C₀ from rfl)
 have htip:pd 2 (pd 2 (pd 2 C₀))≠0:=ClearRate.pair_cubic hpair hw ha₀
 have ht':pd 2 (pd 2 (pd 2 Δ))≠0:=by rw[ht];exact neg_ne_zero.mpr (mul_ne_zero hnA htip)
 have hv':A∣pd 2 (pd 2 (pd 2 Δ)):=by rw[ht];exact dvd_neg.mpr (dvd_mul_right ..)
 have htd:(pd 2 (pd 2 (pd 2 Δ))).totalDegree≤A.totalDegree+(b-3):=by
  rw[ht,totalDegree_neg,totalDegree_mul_of_isDomain hnA htip]
  have hx:(pd 2 (pd 2 (pd 2 C₀))).totalDegree≤b-3:=
   total_of_cap (by simpa only[Nat.sub_sub] using (((hc₁.pd 2).pd 2).pd 2))
  omega
 obtain⟨U₀,A',Q',hx₀,hq₀,hrel⟩:=peel A Q
 obtain⟨W,hw₀,hw₁,hw₂⟩:=hwitness
 obtain⟨L₂,hL₂,hdiv,hdeg₂,hbound⟩:=ClearRate.third_pack hnA hA ⟨A',hx₀⟩ hr hf₁ hn
  hq₀ htop (by have:=(val_bound Δ).trans (show Δ.weightedTotalDegree Fin.val≤6 from Finset.sup_le_iff.mpr hc');omega)
  ht' hv' hw₀ hw₁ hw₂
 have hs₀:=ClearRate.short_square hA (show Δ=B^2-A*C₀ from rfl) hdiv hx
 have hs₁:=ClearRate.clear_square hnA hx₀ hq₀ hrel hs₀
 obtain⟨K,J,N,hK,hN,hcut⟩:=ClearRate.extract_square hnA
  (mul_ne_zero (left_ne_zero_of_mul (show U₀*A'≠0 by rwa[←hx₀])) hL₂) hs₁
 have hnK:K*J≠0:=by rwa[←hK]
 have hk:=left_ne_zero_of_mul hnK
 have hj:=right_ne_zero_of_mul hnK
 have htotal:A.totalDegree=K.totalDegree+J.totalDegree:=by rw[hK,totalDegree_mul_of_isDomain hk hj]
 have hal:(P*R).totalDegree+Q.totalDegree≤2*b-2:=by
  rwa[hΔ₀,totalDegree_mul_of_isDomain hn₁ hn₂] at hd₀
 have htarget:(P*R).totalDegree+(b-2)≤K.totalDegree+(3*b-9):=by clear * - hbl hbh h12 htd hdeg₂ hbound hcut htotal hal; omega
 have hspeed:(swift d₀ L F).Small (fun _=>1) (K.totalDegree+(3*b-9)):=
  fast_size hf₁ hn hu hv ha₁ hb₁ hc₁ (WeightCap.of_total le_rfl)
   (by change 2*1≤b;omega) (by decide:1+0=1)
   (by change (P*R).totalDegree+(b-2*1)+0≤_;omega) (by change 1≤_;clear * - hbl hbh h12 htarget; omega)
   (by rw[weighed_singleton];exact hdeg.trans (degreeOf_le_totalDegree Δ 2)) (after_one 3)
 let L':=2*J*(P*R)
 change A=K*J at hK
 have heL:L=K*L':=by unfold L L';rw[hK];ring
 have hnL:φ L≠0:=by
  have hhφ:φ (P*R)≠0:=low_ne hp hH hl hn₁
  have htwo:(2:Φ)≠0:=by
   rw[show(2:Φ)=(2:ℕ) by norm_num,Ne,CharP.cast_eq_zero_iff Φ 2130706433];decide
  unfold L;rw[map_mul,map_mul,map_ofNat]
  exact mul_ne_zero (mul_ne_zero htwo hAn) hhφ
 rw[heL,map_mul] at hnL
 have hvel:φ N=φ L'*D₀ (φ TT):=by
  apply mul_left_cancel₀ (left_ne_zero_of_mul hnL)
  change F=K*N at hN
  rw[heL,hN,map_mul,map_mul,mul_assoc] at hV
  exact hV
 have hhL:active L' 2:=(low_factor (by rwa[←heL])
  (show K*L'≠0 from fun h=>hnL (by rw[←map_mul,h,map_zero]))).2
 change F=K*N at hN
 rw[hN] at hspeed hfast
 refine⟨L',N,hhL,?_,?_,?_,rapid_contact hp hH hf hvel⟩
 · have hh:WeightCap (fun _:Coord=>1) (1+(K.totalDegree+(3*b-9))) (K*N):=by
    simpa only[swift,ite_true] using hspeed.velocity 3
   apply swift_small d₀ ((ClearRate.two_cap.mul (WeightCap.of_total (le_refl J.totalDegree))).mul
    (WeightCap.of_total (le_refl (P*R).totalDegree))) _ _ _ (after_one 3)
   · apply weight_cancel hk
     rw[weighed_singleton]
     exact hh.mono (by change 1+(K.totalDegree+(3*b-9))≤K.totalDegree+(1+(3*b-9));clear * -; omega)
   · clear * - hd₁ htotal htarget; omega
   change 1≤_
   clear * - hbl hbh h12; omega
 · have hJ:WeightCap Fin.val 0 J:=by
    change WeightCap Fin.val 0 A at ha
    rw[hK] at ha
    exact weight_cancel hk (ha.mono (Nat.zero_le _))
   have hV:WeightCap Fin.val (Fin.val (3:Coord)+3) (K*N):=by
    simpa only[swift,ite_true] using hfast.velocity 3
   have htwo:WeightCap Fin.val 0 (2:MvPolynomial Coord E):=by
    simpa only[map_ofNat] using WeightCap.const (w:=Fin.val) (2:E)
   exact swift_small d₀ ((htwo.mul hJ).mul hpr)
    (weight_cancel hk (hV.mono (Nat.le_add_left _ _))) Dp Dp (after_index 3)
 intro x hx₁ hx₂ hx₃
 have h:eval x L≠0:=rapid_nonzero hf₁ he x hx₁ hx₂ hx₃
 rw[heL,map_mul] at h
 exact right_ne_zero_of_mul h
end Aster71.Plane
end
noncomputable section
namespace Aster71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable {E Φ:Type} [Field E] [Field Φ] [Algebra E Φ]
 {S T U V W A B:Submodule E Φ} {f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable {v:Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀:ℚ} {δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ:MvPolynomial Coord E →ₐ[E] Φ} {u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable {w₁ w₂:Coord→ℕ} {w w':ℕ} {B₀:Box Coord}
variable {K:Type} [Field K] [Algebra K Φ]
variable {ι:Coord} {ν:Coord →₀ ℕ}
variable {d₀:Derivation ℤ E E} {D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable {G A₀ P₀ Q₀ Δ W:MvPolynomial Coord E}
open GCDMonoid
variable {A₁ A₂ B₁ B₂ C₁ L₁ F₁ W₁ U₁:MvPolynomial Coord E}
variable {D₁ L L':Derivation ℤ Φ Φ}
variable {G₁ G₂ Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ t₀ u₀ v₀ β₀ α₀ γ₀ ζ₀:Φ}
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
local notation "SS" => (MvPolynomial.X 2 : MvPolynomial Coord E)
local notation "pd" => MvPolynomial.pderiv
variable {R:MvPolynomial Coord E}
variable {U₂ V₂ J₂:MvPolynomial Coord E}
namespace ClearRate
variable {F K₁ N₁ J:MvPolynomial Coord E}
local notation "cap" => WeightCap (fun _ : Coord => 1)
local notation "sl" => Bevel.slope
local notation "cost" => weightedTotalDegree Bevel.slope
theorem tilt_bounds (F:MvPolynomial Coord E):
  F.totalDegree≤cost F∧cost F≤F.totalDegree+F.weightedTotalDegree Fin.val:=by
 constructor
 · refine Finset.sup_le fun ν hν=> ?_
   apply le_trans _ (Finset.le_sup (f:=Finsupp.weight sl) hν)
   rw[Bevel.slope_eq]
   exact Nat.le_add_right ..
 refine Finset.sup_le fun ν hν=> ?_
 have hh:ν.degree≤F.totalDegree:=le_totalDegree hν
 have hv:Finsupp.weight Fin.val ν≤F.weightedTotalDegree Fin.val:=
  Finset.le_sup (f:=Finsupp.weight Fin.val) hν
 rw[Bevel.slope_eq]
 rw[Finsupp.weight_eq_sum] at hv
 simp[Fin.sum_univ_succ,smul_eq_mul] at hv
 clear * - hh hv; omega
theorem tilt_zero (hf:F.weightedTotalDegree Fin.val=0):cost F=F.totalDegree:=by
 obtain⟨h,h'⟩:=tilt_bounds F
 omega
theorem tilt_quad (hn:F≠0) (hf:2≤F.degreeOf 1):4≤cost F:=by
 obtain⟨ν,hν,hv⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun u=>u (1:Coord))
 rw[degreeOf_eq_sup,hv] at hf
 apply le_trans _ (Finset.le_sup (f:=Finsupp.weight sl) hν)
 rw[Bevel.slope_eq,Contact.deg_eq]
 omega
theorem tilt_product (hp:P≠0) (hq:Q≠0) (h:P.weightedTotalDegree Fin.val=0)
  (hh:Q.totalDegree+2≤cost Q):
  (P*Q).totalDegree+2≤cost (P*Q):=by
 rw[weightedTotalDegree_mul _ _ _ hp hq,totalDegree_mul_of_isDomain hp hq,tilt_zero h]
 omega
theorem tilt_chain (hp:active P 1) (i:ℕ):active ((pd 1)^[i] P) 1:=by
 induction i with
 | zero=>exact hp
 | succ i ih=>
  rw[Function.iterate_succ_apply']
  intro a ha
  apply ih a
  exact mem_vars_iff_degreeOf_ne_zero.mpr fun he=>
   (mem_vars_iff_degreeOf_ne_zero.mp ha)
    (Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le 1 a _).trans_eq he))
theorem tilt_full [CharP E 2130706433] (hP:Squarefree P)
  (hn:P*Q≠0) (hu:(P*Q).degreeOf 1≤4)
  (hd:P*Q∣(pderiv 1 (P*Q))^10) (hh₀:active P 1)
  (hw:(P*Q).weightedTotalDegree Fin.val≤4) (hw₀:2≤P.weightedTotalDegree Fin.val)
  (ht:Q.totalDegree+2≤cost Q):(P*Q).totalDegree+4≤cost (P*Q):=by
 have hp:=left_ne_zero_of_mul hn
 have hq:=right_ne_zero_of_mul hn
 have hh:P∣pderiv 1 (P*Q):=
  (hP.dvd_pow_iff_dvd (by decide:10≠0)).mp ((dvd_mul_right ..).trans hd)
 rw[pderiv_mul] at hh
 have h:P∣Q*pderiv 1 P:=by
  simpa[mul_comm] using ((dvd_add_left (dvd_mul_right P (pderiv 1 Q))).mp
   (show P∣Q*pderiv 1 P+P*pderiv 1 Q by simpa[add_comm,mul_comm] using hh))
 rw[degreeOf_mul_eq hp hq] at hu
 obtain⟨j,hj,hj'⟩:=final_term hp (ι:=1) (by omega)
 let d:=(pderiv (R:=E) (σ:=Coord) 1).restrictScalars ℤ
 have he:P∣Q*(pderiv 1)^[j] P:=iterated_pole (D:=d) hP h j
 obtain⟨U,hU⟩:=he
 have hv:P*U≠0:=hU ▸ mul_ne_zero hq hj
 have hnU:=right_ne_zero_of_mul hv
 have hz:=affine_weight (tilt_chain hh₀ j)
 rw[hj'] at hz
 rw[weightedTotalDegree_mul _ _ _ hp hq] at hw
 have hd:=congrArg (weightedTotalDegree Fin.val) hU
 rw[weightedTotalDegree_mul _ _ _ hq hj,weightedTotalDegree_mul _ _ _ hp hnU] at hd
 have hu₀:=tilt_zero (show U.weightedTotalDegree Fin.val=0 by clear * - hw hw₀ hz hd; omega)
 have he:=congrArg (weightedTotalDegree sl) hU
 rw[weightedTotalDegree_mul _ _ _ hq hj,weightedTotalDegree_mul _ _ _ hp hnU,hu₀] at he
 have h₁:=congrArg totalDegree hU
 rw[totalDegree_mul_of_isDomain hq hj,totalDegree_mul_of_isDomain hp hnU] at h₁
 have h₂:=(tilt_bounds ((pd 1)^[j] P)).1
 rw[weightedTotalDegree_mul _ _ _ hp hq,totalDegree_mul_of_isDomain hp hq]
 clear * - ht he h₁ h₂; omega
theorem shorten_edge [CharP E 2130706433] (ha:active A₀ 0) (hn:A₀≠0)
  (hB:B₁.weightedTotalDegree Fin.val≤3) (he:Δ=B₁^2-A₀*C₁)
  (hr:R∣A₀) (hrel:Δ=P*(R*Q)) (hΔ:Δ≠0) (hact:active Δ 2) (hw:Δ.weightedTotalDegree Fin.val≤6)
  (hP:Squarefree P) (hQ:0<Q.degreeOf 2)
  (hu:U₂*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ)
  (hv:Q*V₂=pathD d₀ Δ*B₁-pd 2 Δ*C₁)
  (hl:Δ.degreeOf 2=1) (hh:pd 2 Δ∣(pd 1 (pd 2 Δ))^10)
  (hL:2≤P.weightedTotalDegree Fin.val):
  ∃J K U:MvPolynomial Coord E,A₀=K*J ∧
   numerator d₀ A₀ B₁ R P U₂ V₂=K*U∧J.totalDegree+3≤Q.totalDegree ∧
   J.totalDegree+2≤(pd 2 Q).totalDegree∧pd 2 Δ=P*(R*pd 2 Q) ∧
   ((J.totalDegree+3≤(pd 2 Q).totalDegree∧J.totalDegree+4≤Q.totalDegree) ∨
    (pd 2 Δ).totalDegree+4≤cost (pd 2 Δ)):=by
 have hPQ:P*(R*Q)≠0:=by rwa[←hrel]
 have hRQ:=right_ne_zero_of_mul hPQ
 have hR:=left_ne_zero_of_mul hRQ
 have h₂:R.degreeOf 2=0:=low_dvd ha hn hr _ Dp
 have h₂':P.degreeOf 2=0:=by
  rw[hrel,degreeOf_mul_eq (left_ne_zero_of_mul hPQ) hRQ,
   degreeOf_mul_eq hR (right_ne_zero_of_mul hRQ)] at hl
  omega
 have hp:=low_shorten (low_factor (by rwa[←hrel]:active (P*(R*Q)) 2) hPQ).1 h₂'
 have hlead:pd 2 Δ=P*(R*pd 2 Q):=by
  rw[hrel,pderiv_mul,pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero h₂',
   pderiv_eq_zero_of_degreeOf_eq_zero h₂,zero_mul,zero_add,zero_mul,zero_add]
 have hsize:(pd 2 Δ).degreeOf 1≤4:=by
  have hh₀:WeightCap Fin.val 6 Δ:=Finset.sup_le_iff.mp hw
  have hh₁:WeightCap Fin.val 4 (pd 2 Δ):=hh₀.pd 2
  simpa using (val_axis (pd 2 Δ) 1).trans
   (show(pd 2 Δ).weightedTotalDegree Fin.val≤4 from Finset.sup_le_iff.mpr hh₁)
 have hne:pd 2 Δ≠0:=partial_drop (by omega) (by omega)
 let N:=numerator d₀ A₀ B₁ R P U₂ V₂
 have hadd:A₀∣pd 2 Q*N:=by
  apply clear hn ha hΔ he (lead_square ha hB he hl) _ (numerator_formula hrel hu hv)
  rw[hlead,hrel];unfold N;ring
 obtain⟨J,K,V,hA,hJ,hco⟩:=peel A₀ (pd 2 Q)
 have hk:K∣N:=by
  rw[hA,hJ,mul_assoc] at hadd
  rw[hA] at hn
  exact hco.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left (left_ne_zero_of_mul hn)).mp hadd)
 obtain⟨U,hU⟩:=hk
 refine⟨J,K,U,(hA.trans (mul_comm ..)),hU,?_⟩
 rw[hlead] at hne hsize hh
 have hlarge:=large_companion hP hne hsize hh
 have hlead':=right_ne_zero_of_mul hne
 have hnot:=right_ne_zero_of_mul hlead'
 have hnot':J*V≠0:=by rwa[←hJ]
 have hsmall:J.degreeOf 1=0:=low_dvd ha hn ⟨K,hA⟩ _ Dp
 have hsmall':R.degreeOf 1=0:=low_dvd ha hn hr _ Dp
 have hval:=affine_weight hp
 rw[degreeOf_mul_eq hR hnot,hsmall',hJ,degreeOf_mul_eq (left_ne_zero_of_mul hnot') (right_ne_zero_of_mul hnot'),hsmall] at hlarge
 have hV:=degreeOf_le_totalDegree V 1
 have hstep:(pd 2 Q).totalDegree+1≤Q.totalDegree:=by
  obtain⟨x,hx,he⟩:=(pd 2 Q).support.exists_mem_eq_sup (support_nonempty.mpr hnot) Finsupp.degree
  have hy:=mem_support_iff.mp hx
  rw[coeff_pderiv] at hy
  have hz:=le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hy))
  change Finsupp.degree (x+Finsupp.single (2:Coord) 1)≤Q.totalDegree at hz
  rw[map_add Finsupp.degree,Finsupp.degree_single] at hz
  exact(Nat.add_le_add_right he.le 1).trans hz
 have hQ':0<Q.totalDegree:=hQ.trans_le (degreeOf_le_totalDegree Q 2)
 rw[hJ,totalDegree_mul_of_isDomain (left_ne_zero_of_mul hnot') (right_ne_zero_of_mul hnot')] at hstep
 refine⟨by omega,?_,hlead,?_⟩
 · rw[hJ,totalDegree_mul_of_isDomain (left_ne_zero_of_mul hnot') (right_ne_zero_of_mul hnot')];omega
 by_cases hvv:3≤V.totalDegree
 · left
   rw[hJ,totalDegree_mul_of_isDomain (left_ne_zero_of_mul hnot') (right_ne_zero_of_mul hnot')]
   constructor<;>omega
 right
 have hw₀:WeightCap Fin.val 6 Δ:=Finset.sup_le_iff.mp hw
 have hw₁:WeightCap Fin.val 4 (pd 2 Δ):=hw₀.pd 2
 rw[hlead] at hw₁ ⊢
 apply tilt_full hP hne hsize hh hp (Finset.sup_le_iff.mpr hw₁) hL
 have hwA:=univariate_degree ha
 have hwJ:J.weightedTotalDegree Fin.val=0:=by
  have hneA:J*K≠0:=by rwa[←hA]
  rw[hA,weightedTotalDegree_mul _ _ _ (left_ne_zero_of_mul hneA) (right_ne_zero_of_mul hneA)] at hwA
  clear * - hwA; omega
 have hwR:R.weightedTotalDegree Fin.val=0:=by
  obtain⟨W,hW⟩:=hr
  rw[hW] at hn hwA
  rw[weightedTotalDegree_mul _ _ _ hR (right_ne_zero_of_mul hn)] at hwA
  clear * - hwA; omega
 apply tilt_product hR hnot hwR
 rw[hJ]
 apply tilt_product (left_ne_zero_of_mul hnot') (right_ne_zero_of_mul hnot') hwJ
 have hcost:=tilt_quad (right_ne_zero_of_mul hnot') (by omega)
 clear * - hL hlarge hval hV hvv hcost; omega
theorem tilt_top [CharP E 2130706433]
  (ha:active A₀ 0) (hB:B₁.weightedTotalDegree Fin.val≤3)
  (he:Δ=B₁^2-A₀*C₁) (hl:Δ.degreeOf 2=1)
  (hC:WeightCap sl 15 C₁):
  2*cost (pd 2 B₁)≤A₀.totalDegree+11 ∧
  cost (pd 2 Δ)≤ max (cost B₁+cost (pd 2 B₁)) (A₀.totalDegree+13):=by
 have h₀:=ha.silent (show(0:Coord)<2 by decide)
 have hc:pd 2 (pd 2 Δ)=0:=
  pderiv_eq_zero_of_degreeOf_eq_zero (by have:=degreeOf_pderiv_le_sub_one 2 Δ;omega)
 have hb':pd 2 (pd 2 B₁)=0:=
  pderiv_eq_zero_of_degreeOf_eq_zero (by
   have:=degreeOf_pderiv_le_sub_one 2 B₁;have:=val_bound B₁;omega)
 have hh:pd 2 Δ=2*B₁*pd 2 B₁-A₀*pd 2 C₁:=by
  rw[he,sq,map_sub,pderiv_mul,pderiv_mul,h₀];ring
 have ha₁:WeightCap sl A₀.totalDegree A₀:=Finset.sup_le_iff.mp (tilt_zero (univariate_degree ha)).le
 have ht:WeightCap sl 0 (2:MvPolynomial Coord E):=by
  simpa only[map_ofNat] using WeightCap.const (w:=sl) (2:E)
 have hb₁:WeightCap sl (cost B₁) B₁:=Finset.sup_le_iff.mp le_rfl
 constructor
 · have eq:2*(pd 2 B₁*pd 2 B₁)=A₀*pd 2 (pd 2 C₁):=by
    rw[he,sq,map_sub,pderiv_mul,pderiv_mul,h₀,zero_mul,zero_add,map_sub,
     map_add,pderiv_mul,pderiv_mul,pderiv_mul,h₀,hb'] at hc
    linear_combination hc
   by_cases hz:pd 2 B₁=0
   · simp[hz,weightedTotalDegree]
   have hv:WeightCap sl (A₀.totalDegree+11) (2*(pd 2 B₁*pd 2 B₁)):=by
    rw[eq]
    exact(ha₁.mul ((hC.pd 2).pd 2)).mono (by change _+(15-2-2)≤_;omega)
   have hdeg:cost (2*(pd 2 B₁*pd 2 B₁))≤_:=Finset.sup_le_iff.mpr hv
   rw[weightedTotalDegree_mul _ _ _ two (mul_ne_zero hz hz),weightedTotalDegree_mul _ _ _ hz hz] at hdeg
   omega
 · apply Finset.sup_le_iff.mpr
   rw[hh]
   have hv:WeightCap sl (cost (pd 2 B₁)) (pd 2 B₁):=Finset.sup_le_iff.mp le_rfl
   exact(((ht.mul hb₁).mul hv).mono (by omega)).sub
    ((ha₁.mul (hC.pd 2)).mono (by change A₀.totalDegree+(15-2)≤_;omega))
theorem lower_edge [CharP E 2130706433]
  (ha:active A₀ 0) (hB:B₁.weightedTotalDegree Fin.val≤3)
  (he:Δ=B₁^2-A₀*C₁) (hl:Δ.degreeOf 2=1)
  (hA:A₀.totalDegree≤b-2) (hb₁:B₁.totalDegree≤b-1)
  (hC:cap b C₁) (hb:8≤b)
  (hn:K₁≠0) (hq:Q≠0)
  (h₁:A₀.totalDegree+4≤Q.totalDegree+K₁.totalDegree)
  (h₂:max A₀.totalDegree (pd 2 B₁).totalDegree+B₁.totalDegree+b≤Q.totalDegree+K₁.totalDegree+(1+(2*b-6)))
  (hc:Q*(K₁*N₁)=pathD d₀ Δ*(A₀*TT+B₁)-pd 2 Δ*(B₁*TT+C₁)-2*Δ*headRise d₀ A₀ B₁):
  cap (1+(2*b-6)) N₁:=by
 obtain⟨hl₁,hl₂,hl₃⟩:=first_bounds ha hB he hl hC hb
 let k:=max A₀.totalDegree (pd 2 B₁).totalDegree
 have hk:k≤b-2:=by unfold k;clear * - hA hb₁ hb hl₁ hl₃; omega
 have hs:k+B₁.totalDegree+b≤Q.totalDegree+K₁.totalDegree+(1+(2*b-6)):=by
  exact h₂
 have hv:pd 2 Δ=2*B₁*pd 2 B₁-A₀*pd 2 C₁:=by
  rw[he,sq,map_sub,pderiv_mul,pderiv_mul,ha.silent (show(0:Coord)<2 by decide)];ring
 have hX:Q*(K₁*N₁)=A₀*(2*pathD d₀ B₁*(B₁*TT+C₁)-pathD d₀ C₁*(A₀*TT+B₁)
   + pd 2 C₁*(B₁*TT+C₁)+(pathD d₀ A₀+2*pd 2 B₁)*(C₁*TT)) -
   (pathD d₀ A₀+2*pd 2 B₁)*B₁*(C₁+2*B₁*TT):=by
  rw[hc,hv,he,map_sub,Derivation.leibniz_pow,Derivation.leibniz]
  simp only[smul_eq_mul,nsmul_eq_mul,headRise]
  ring
 have ha₁:=WeightCap.of_total (le_rfl:A₀.totalDegree≤_)
 have ht:=WeightCap.of_total (le_rfl:B₁.totalDegree≤_)
 have htk:cap k (pathD d₀ A₀+2*pd 2 B₁):=
  ((path d₀ ha₁).mono (le_max_left ..)).add
   ((two_cap.mul (WeightCap.of_total (le_rfl:(pd 2 B₁).totalDegree≤_))).mono
    (by rw[zero_add];exact le_max_right ..))
 have htc:cap 1 TT:=WeightCap.var 3
 have hbt:cap b (B₁*TT+C₁):=((ht.mul htc).mono (by clear * - hb₁ hb hl₁ hl₃; omega)).add hC
 have hat:cap (b-1) (A₀*TT+B₁):=((ha₁.mul htc).mono (by clear * - hb₁ hb hl₁ hl₃ hk; omega)).add (ht.mono hb₁)
 apply weight_cancel hn
 apply weight_cancel hq
 rw[hX,weighed_singleton,weighed_singleton]
 let m:=b+(b-1)
 have hi:cap m (2*pathD d₀ B₁*(B₁*TT+C₁)-pathD d₀ C₁*(A₀*TT+B₁)
    + pd 2 C₁*(B₁*TT+C₁)+(pathD d₀ A₀+2*pd 2 B₁)*(C₁*TT)):=by
  unfold m
  exact(((((two_cap.mul (path d₀ ht)).mul hbt).mono (by omega)).sub
   ((path d₀ hC).mul hat)).add (((hC.pd 2).mul hbt).mono
    (by change b-1+b≤_;omega))).add ((htk.mul (hC.mul htc)).mono (by clear * - hb₁ hb hl₁ hl₃ hk; omega))
 exact((ha₁.mul hi).mono (by unfold m;clear * - hb h₁ hl₁ hl₃; omega)).sub (((htk.mul ht).mul
  (hC.add (((two_cap.mul ht).mul htc).mono (by clear * - hb₁ hb hl₁ hl₃; omega)))).mono (by omega))
theorem cut_edge [CharP E 2130706433]
  (ha:active A₀ 0) (hB:B₁.weightedTotalDegree Fin.val≤3)
  (he:Δ=B₁^2-A₀*C₁) (hl:Δ.degreeOf 2=1)
  (hA:A₀.totalDegree≤b-2) (hb₁:B₁.totalDegree≤b-1)
  (hC:cap b C₁) (hb:8≤b) (hn:A₀≠0) (hΔ:Δ≠0)
  (h₀:A₀=K₁*J) (h₁:J.totalDegree+3≤Q.totalDegree)
  (h₂:J.totalDegree+2≤(pd 2 Q).totalDegree)
  (h₃:Δ=P*(R*Q)) (h₄:pd 2 Δ=P*(R*pd 2 Q))
  (hc:Q*(K₁*N₁)=pathD d₀ Δ*(A₀*TT+B₁)-pd 2 Δ*(B₁*TT+C₁)-2*Δ*headRise d₀ A₀ B₁)
  (h12:b=12) (hsC:WeightCap sl 15 C₁)
  (hT:(J.totalDegree+3≤(pd 2 Q).totalDegree∧J.totalDegree+4≤Q.totalDegree) ∨
   (pd 2 Δ).totalDegree+4≤cost (pd 2 Δ))
  (hN:(P*R).totalDegree+10≤K₁.totalDegree+18→cap (1+(K₁.totalDegree+18)) (K₁*N₁))
  (ha₀:WeightCap Fin.val 0 A₀) (hpr:WeightCap Fin.val 2 (P*R))
  (hf:(swift d₀ (2*A₀*(P*R)) (K₁*N₁)).Small Fin.val 3):
  (swift d₀ (2*J*(P*R)) N₁).Small (fun _=>1) (2*b-6) ∧
  (swift d₀ (2*J*(P*R)) N₁).Small Fin.val 3:=by
 have hn':K₁*J≠0:=by rwa[←h₀]
 have hk:=left_ne_zero_of_mul hn'
 have hj:=right_ne_zero_of_mul hn'
 have h₅:A₀.totalDegree=K₁.totalDegree+J.totalDegree:=by rw[h₀,totalDegree_mul_of_isDomain hk hj]
 rw[←mul_assoc] at h₃ h₄
 have hh:P*R*Q≠0:=by rwa[←h₃]
 have hq:=right_ne_zero_of_mul hh
 have hp:=left_ne_zero_of_mul hh
 have hh':P*R*pd 2 Q≠0:=by
  rw[←h₄];exact partial_drop (by omega) (by omega)
 have he₁:Δ.totalDegree=(P*R).totalDegree+Q.totalDegree:=by
  rw[h₃,totalDegree_mul_of_isDomain hp hq]
 have he₂:(pd 2 Δ).totalDegree=(P*R).totalDegree+(pd 2 Q).totalDegree:=by
  rw[h₄,totalDegree_mul_of_isDomain hp (right_ne_zero_of_mul hh')]
 have hval:Δ.totalDegree≤2*b-2:=by
  apply total_of_cap
  rw[he,sq]
  exact(((WeightCap.of_total hb₁).mul (WeightCap.of_total hb₁)).mono (by clear * - h12 hT hN; omega)).sub
   (((WeightCap.of_total hA).mul hC).mono (by clear * - h12 hT hN; omega))
 have hnum:cap (1+(2*b-6)) N₁∧J.totalDegree+(P*R).totalDegree≤2*b-6:=by
  by_cases hh':(P*R).totalDegree+10≤K₁.totalDegree+18
  · refine⟨?_,by clear * - hA h12 hT hN h₅ he₁ hval hh'; omega⟩
    apply weight_cancel hk
    rw[weighed_singleton]
    exact(hN hh').mono (by clear * - h12; omega)
  obtain⟨ht,hu,hv⟩:=first_bounds ha hB he hl hC hb
  obtain⟨hz₀,hz₁⟩:=tilt_top ha hB he hl hsC
  have hz₂:=(tilt_bounds B₁).2
  have hₐ:A₀.totalDegree+4≤Q.totalDegree+K₁.totalDegree:=by clear * - hB h₁ h₂ h12 hT hN h₅ he₁ he₂ hh' ht hu hv hz₀ hz₁ hz₂; omega
  have hᵦ:max A₀.totalDegree (pd 2 B₁).totalDegree+B₁.totalDegree+b ≤
    Q.totalDegree+K₁.totalDegree+(1+(2*b-6)):=by clear * - hB h₂ h12 hT hN h₅ he₁ he₂ hval hh' ht hu hv hz₀ hz₁ hz₂ hₐ; omega
  exact⟨lower_edge ha hB he hl hA hb₁ hC hb hk hq hₐ hᵦ hc,by clear * - hB h12 h₅ he₁ hval hh' hz₀ hz₂ hₐ hᵦ; omega⟩
 constructor
 · have hJ:=WeightCap.of_total (le_rfl:J.totalDegree≤_)
   have hP:=WeightCap.of_total (le_rfl:(P*R).totalDegree≤_)
   exact swift_small d₀ ((two_cap.mul hJ).mul hP)
    hnum.1
    (by omega) (by change 1≤_;clear * - h12; omega) (after_one 3)
 have hJ:WeightCap Fin.val 0 J:=by
  rw[h₀] at ha₀
  exact weight_cancel hk (ha₀.mono (Nat.zero_le _))
 have hV:WeightCap Fin.val (Fin.val (3:Coord)+3) (K₁*N₁):=by
  simpa only[swift,ite_true] using hf.velocity 3
 have htwo:WeightCap Fin.val 0 (2:MvPolynomial Coord E):=by
  simpa only[map_ofNat] using WeightCap.const (w:=Fin.val) (2:E)
 exact swift_small d₀ ((htwo.mul hJ).mul hpr)
  (weight_cancel hk (hV.mono (Nat.le_add_left _ _))) Dp Dp (after_index 3)
theorem cut_long [CharP E 2130706433] (ha:active A₀ 0) (hn:A₀≠0)
  (hB:B₁.weightedTotalDegree Fin.val≤3) (he:Δ=B₁^2-A₀*C₁)
  (hr:R∣A₀) (hrel:Δ=P*(R*Q)) (hΔ:Δ≠0) (hact:active Δ 2) (hw:Δ.weightedTotalDegree Fin.val≤6)
  (hQ:0<Q.degreeOf 2) (hwP:P.weightedTotalDegree Fin.val≤1)
  (hu:U₂*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ)
  (hv:Q*V₂=pathD d₀ Δ*B₁-pd 2 Δ*C₁)
  (hB₁:B₁.totalDegree≤11) (hC:cap 12 C₁) (hD:Δ.totalDegree≤22):
  ∃J K U:MvPolynomial Coord E,A₀=K*J ∧
   numerator d₀ A₀ B₁ R P U₂ V₂=K*U∧(P*R).totalDegree≤K.totalDegree+20:=by
 have hΔ':Δ=P*R*Q:=by rw[hrel,mul_assoc]
 have hpn:P*R*Q≠0:=by rwa[←hΔ']
 rw[hΔ',totalDegree_mul_of_isDomain (left_ne_zero_of_mul hpn) (right_ne_zero_of_mul hpn)] at hD
 by_cases hq:2≤Q.totalDegree
 · exact⟨A₀,1,_,(one_mul _).symm,(one_mul _).symm,by omega⟩
 have hqv:=degreeOf_le_totalDegree Q 2
 have hpd:=val_bound P
 have hPQ:P*(R*Q)≠0:=by rwa[←hrel]
 have hRQ:=right_ne_zero_of_mul hPQ
 have hR:=left_ne_zero_of_mul hRQ
 have h₂:R.degreeOf 2=0:=low_dvd ha hn hr _ Dp
 have hl:Δ.degreeOf 2=1:=by
  rw[hrel,degreeOf_mul_eq (left_ne_zero_of_mul hPQ) hRQ,
   degreeOf_mul_eq hR (right_ne_zero_of_mul hRQ)]
  clear * - hQ hwP hq hqv hpd h₂; omega
 have h₂':P.degreeOf 2=0:=by omega
 have hlead:pd 2 Δ=P*(R*pd 2 Q):=by
  rw[hrel,pderiv_mul,pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero h₂',
   pderiv_eq_zero_of_degreeOf_eq_zero h₂,zero_mul,zero_add,zero_mul,zero_add]
 have hne:pd 2 Δ≠0:=partial_drop (by omega) (by omega)
 let N:=numerator d₀ A₀ B₁ R P U₂ V₂
 have hadd:A₀∣pd 2 Q*N:=by
  apply clear hn ha hΔ he (lead_square ha hB he hl) _ (numerator_formula hrel hu hv)
  rw[hlead,hrel];unfold N;ring
 obtain⟨J,K,V,hA,hJ,hco⟩:=peel A₀ (pd 2 Q)
 have hk:K∣N:=by
  rw[hA,hJ,mul_assoc] at hadd
  rw[hA] at hn
  exact hco.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left (left_ne_zero_of_mul hn)).mp hadd)
 obtain⟨U,hU⟩:=hk
 refine⟨J,K,U,(hA.trans (mul_comm ..)),hU,?_⟩
 rw[hlead] at hne
 have hlead':=right_ne_zero_of_mul hne
 have hnot:=right_ne_zero_of_mul hlead'
 have hnot':J*V≠0:=by rwa[←hJ]
 have hstep:(pd 2 Q).totalDegree+1≤Q.totalDegree:=by
  obtain⟨x,hx,he⟩:=(pd 2 Q).support.exists_mem_eq_sup (support_nonempty.mpr hnot) Finsupp.degree
  have hy:=mem_support_iff.mp hx
  rw[coeff_pderiv] at hy
  have hz:=le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hy))
  change Finsupp.degree (x+Finsupp.single (2:Coord) 1)≤Q.totalDegree at hz
  rw[map_add Finsupp.degree,Finsupp.degree_single] at hz
  exact(Nat.add_le_add_right he.le 1).trans hz
 have hj:J.totalDegree=0:=by
  rw[hJ,totalDegree_mul_of_isDomain (left_ne_zero_of_mul hnot') (right_ne_zero_of_mul hnot')] at hstep
  clear * - hQ hq hqv hstep; omega
 have hAK:A₀.totalDegree=K.totalDegree:=by
  rw[hA] at hn ⊢
  rw[totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),hj,zero_add]
 by_cases hka:1≤K.totalDegree
 · clear * - hQ hD hq hqv hka; omega
 obtain⟨ht,hu₀,_⟩:=first_bounds ha hB he hl hC Dp
 rw[hlead,←mul_assoc,totalDegree_mul_of_isDomain (left_ne_zero_of_mul hpn) hnot] at hu₀
 clear * - hQ hB₁ hq hqv hstep hAK hka ht hu₀; omega
end ClearRate
set_option maxHeartbeats 3200000 in
theorem Flow.edge [CharP Φ 2130706433] [CharP E 2130706433]
  (hp:Banner.principal φ H) (hφ:Fractions φ.toRingHom) (hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2) (ha₀:pd 3 (pd 3 H)≠0)
  (hf:Flow φ d₀ D₀) (hz:D₀ z=0) (ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (hw:WeightCap Fin.val 6 H) (hb:H.totalDegree≤b) (hbl:8≤b) (hbh:b≤39)
  (h12:b=12) (hslope:WeightCap Bevel.slope 15 H)
  (hsmall:(middle H^2-pd 3 (pd 3 H)*rootPart H).degreeOf 2≤2):
  ∃R V s t,Quick d₀ H R V s t∧((s=3*b-6∧t=2)∨(s=2*b-6∧t=3)):=by
 let G:=pd 3 H
 let A:=pd 3 G
 let B:=middle H
 let C₀:=rootPart H
 let Δ:=B^2-A*C₀
 have he:Δ=G^2-A*(H+H):=by
  unfold Δ B A G C₀ rootPart middle
  ring
 have hh:φ H=0:=(hp _).mpr dvd_rfl
 have he':φ G^2=φ Δ:=by rw[he,map_sub,map_pow,map_mul,map_add,hh];ring
 have hg:G.degreeOf 3=1:=by
  have hl:=degree_if_partial ha₀
  have hu:=degreeOf_pderiv_le_sub_one 3 H
  unfold G;omega
 have hh':G=A*TT+B:=by unfold B A G middle;ring
 obtain⟨hA,hB,hC⟩:=quad_active hw (hb.trans (by omega))
 have hAn:φ A≠0:=low_ne hp hH (hA.weaken Dp) ha₀
 have hΔ:active Δ 2:=by
  rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
  exact kept_iff.mp ((kept_iff.mpr (mult_active hB hB)).sub
   (kept_iff.mpr (mult_active (hA.weaken Dp) hC)))
 have hn:Δ≠0:=fun h=>pow_ne_zero 2 hH (he'.trans (by rw[h,map_zero]))
 obtain⟨ha,hb',hc⟩:=quad_ranges hw Dp
 have hc':WeightCap Fin.val 6 Δ:=by
  rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
  exact(hb'.mul hb').sub (ha.mul hc)
 obtain⟨R,P,Q,U,V,hr,hf₁,hdq,hwp,hsq,htop,hu,hv⟩:=hf.priced_quotients hp hφ hH hd hg hH hz ht hs hA hAn hB
  (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' rfl
 let L:=2*A*(P*R)
 let F:=numerator d₀ A B R P U V
 have hΔ₀:Δ=P*R*Q:=by rw[hf₁,mul_assoc]
 have hn':P*R*Q≠0:=hΔ₀ ▸ hn
 have hn₁:=left_ne_zero_of_mul hn'
 have hn₂:=right_ne_zero_of_mul hn'
 have hl:active (P*R) 2:=(low_factor (by rwa[←hΔ₀]) hn').1
 have hL:active L 2:=mult_active (mult_active
  (kept_iff.mp (by simpa only[map_ofNat] using WeightCap.const (w:=mask (2:Coord)) (2:E)))
  (hA.weaken Dp)) hl
 have hdeg:1≤Δ.degreeOf 2:=by rw[hΔ₀,degreeOf_mul_eq hn₁ hn₂];omega
 have hV:φ F=φ L*D₀ (φ TT):=hf.velocity hA hAn hB hΔ he' hh' hH rfl hf₁ hu hv
 obtain⟨ha₁,hb₁,hc₁⟩:=quad_ranges (WeightCap.of_total hb) (show 2*1≤b by omega)
 have hwr:R.weightedTotalDegree Fin.val=0:=by
  obtain⟨D,hD⟩:=hr
  have hh:=univariate_degree hA
  change A.weightedTotalDegree _=0 at hh
  have hnA:A≠0:=ha₀
  change A=R*D at hD
  rw[hD] at hh hnA
  rw[weightedTotalDegree_mul _ _ _ (left_ne_zero_of_mul hnA) (right_ne_zero_of_mul hnA)] at hh
  omega
 by_cases hw₁:P.weightedTotalDegree Fin.val≤1
 · have hpr:WeightCap Fin.val 1 (P*R):=
    (show WeightCap Fin.val 1 P from Finset.sup_le_iff.mp hw₁).mul
     (show WeightCap Fin.val 0 R from Finset.sup_le_iff.mp hwr.le)
   have hfast:(swift d₀ L F).Small Fin.val 2:=
    fast_size hf₁ hn hu hv ha hb' hc hpr Dp (by decide:(2:Coord).val+1=(3:Coord).val)
    Dp Dp (by have:=val_bound Δ;change 2≤_;omega) (after_index 3)
   have hnA:A≠0:=ha₀
   have hx:=numerator_formula hf₁ hu hv
   have hd₀:Δ.totalDegree≤2*b-2:=by
    apply total_of_cap
    rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
    exact((hb₁.mul hb₁).mono (by change b-1+(b-1)≤_;clear * - h12; omega)).sub
     ((ha₁.mul hc₁).mono (by change b-2*1+b≤_;clear * - h12; omega))
   have hd₁:A.totalDegree≤b-2:=total_of_cap ha₁
   obtain⟨J,K,N,hK,hN,hbound⟩:=ClearRate.cut_long hA hnA (Finset.sup_le_iff.mpr hb')
    (show Δ=B^2-A*C₀ from rfl) hr hf₁ hn hΔ (Finset.sup_le_iff.mpr hc') hdq hw₁ hu hv
    ((total_of_cap hb₁).trans (by change b-1≤11;omega)) (hc₁.mono (by omega)) (by clear * - h12 hd₀; omega)
   change A=K*J at hK
   have hnK:K*J≠0:=by rwa[←hK]
   have hk:=left_ne_zero_of_mul hnK
   have hj:=right_ne_zero_of_mul hnK
   have htotal:A.totalDegree=K.totalDegree+J.totalDegree:=by rw[hK,totalDegree_mul_of_isDomain hk hj]
   have hal:(P*R).totalDegree+Q.totalDegree≤2*b-2:=by
    rwa[hΔ₀,totalDegree_mul_of_isDomain hn₁ hn₂] at hd₀
   have htarget:(P*R).totalDegree+(b-2)≤K.totalDegree+(3*b-6):=by clear * - h12 hbound; omega
   have hspeed:(swift d₀ L F).Small (fun _=>1) (K.totalDegree+(3*b-6)):=
    fast_size hf₁ hn hu hv ha₁ hb₁ hc₁ (WeightCap.of_total le_rfl)
     (by change 2*1≤b;omega) (by decide:1+0=1)
     (by change (P*R).totalDegree+(b-2*1)+0≤_;omega) (by change 1≤_;clear * - h12; omega)
     (by rw[weighed_singleton];exact hdeg.trans (degreeOf_le_totalDegree Δ 2)) (after_one 3)
   let L':=2*J*(P*R)
   change A=K*J at hK
   have heL:L=K*L':=by unfold L L';rw[hK];ring
   have hnL:φ L≠0:=by
    have hhφ:φ (P*R)≠0:=low_ne hp hH hl hn₁
    have htwo:(2:Φ)≠0:=by
     rw[show(2:Φ)=(2:ℕ) by norm_num,Ne,CharP.cast_eq_zero_iff Φ 2130706433];decide
    unfold L;rw[map_mul,map_mul,map_ofNat]
    exact mul_ne_zero (mul_ne_zero htwo hAn) hhφ
   rw[heL,map_mul] at hnL
   have hvel:φ N=φ L'*D₀ (φ TT):=by
    apply mul_left_cancel₀ (left_ne_zero_of_mul hnL)
    change F=K*N at hN
    rw[heL,hN,map_mul,map_mul,mul_assoc] at hV
    exact hV
   have hhL:active L' 2:=(low_factor (by rwa[←heL])
    (show K*L'≠0 from fun h=>hnL (by rw[←map_mul,h,map_zero]))).2
   change F=K*N at hN
   rw[hN] at hspeed hfast
   refine⟨L',N,3*b-6,2,⟨hhL,?_,?_,?_,rapid_contact hp hH hf hvel⟩,Or.inl ⟨rfl,rfl⟩⟩
   · have hh:WeightCap (fun _:Coord=>1) (1+(K.totalDegree+(3*b-6))) (K*N):=by
      simpa only[swift,ite_true] using hspeed.velocity 3
     apply swift_small d₀ ((ClearRate.two_cap.mul (WeightCap.of_total (le_refl J.totalDegree))).mul
      (WeightCap.of_total (le_refl (P*R).totalDegree))) _ _ _ (after_one 3)
     · apply weight_cancel hk
       rw[weighed_singleton]
       exact hh.mono (by change 1+(K.totalDegree+(3*b-6))≤K.totalDegree+(1+(3*b-6));omega)
     · clear * - hd₁ htotal htarget; omega
     change 1≤_
     clear * - h12; omega
   · have hJ:WeightCap Fin.val 0 J:=by
      change WeightCap Fin.val 0 A at ha
      rw[hK] at ha
      exact weight_cancel hk (ha.mono (Nat.zero_le _))
     have hV:WeightCap Fin.val (Fin.val (3:Coord)+2) (K*N):=by
      simpa only[swift,ite_true] using hfast.velocity 3
     have htwo:WeightCap Fin.val 0 (2:MvPolynomial Coord E):=by
      simpa only[map_ofNat] using WeightCap.const (w:=Fin.val) (2:E)
     exact swift_small d₀ ((htwo.mul hJ).mul hpr)
      (weight_cancel hk (hV.mono (Nat.le_add_left _ _))) Dp Dp (after_index 3)
   intro x hx₁ hx₂ hx₃
   have h:eval x L≠0:=rapid_nonzero hf₁ he x hx₁ hx₂ hx₃
   rw[heL,map_mul] at h
   exact right_ne_zero_of_mul h
 have hd₁:Δ.degreeOf 2=1:=by
  change Δ.degreeOf 2≤2 at hsmall
  by_contra he₂
  exact hw₁ (Conic.quadratic_price hp hφ hH hd hg hf hz ht hs hA hAn hB
   (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' hf₁ hn htop hsq (by omega))
 have hpd:=hf.linear_case hp hφ hH hd hg hz ht hs hA hAn hB
  (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' hd₁
 obtain⟨J,K,N,hK,hN,hj,hj',hl',hTilt⟩:=
  ClearRate.shorten_edge hA (show A≠0 from ha₀) (Finset.sup_le_iff.mpr hb') (show Δ=B^2-A*C₀ from rfl)
  hr hf₁ hn hΔ (Finset.sup_le_iff.mpr hc') hsq hdq hu hv hd₁ hpd (by omega)
 have hpr:WeightCap Fin.val 2 (P*R):=
  (show WeightCap Fin.val 2 P from Finset.sup_le_iff.mp hwp).mul
   (show WeightCap Fin.val 0 R from Finset.sup_le_iff.mp hwr.le)
 have hfast:(swift d₀ L F).Small Fin.val 3:=
  fast_size hf₁ hn hu hv ha hb' hc hpr Dp (by decide:(2:Coord).val+1=(3:Coord).val)
  Dp Dp (by have:=val_bound Δ;change 2≤_;omega) (after_index 3)
 let L':=2*J*(P*R)
 change A=K*J at hK
 have heL:L=K*L':=by unfold L L';rw[hK];ring
 have hnL:φ L≠0:=by
  have hhφ:φ (P*R)≠0:=low_ne hp hH hl hn₁
  have htwo:(2:Φ)≠0:=by
   rw[show(2:Φ)=(2:ℕ) by norm_num,Ne,CharP.cast_eq_zero_iff Φ 2130706433];decide
  unfold L;rw[map_mul,map_mul,map_ofNat]
  exact mul_ne_zero (mul_ne_zero htwo hAn) hhφ
 rw[heL,map_mul] at hnL
 have hv':φ N=φ L'*D₀ (φ TT):=by
  apply mul_left_cancel₀ (left_ne_zero_of_mul hnL)
  change F=K*N at hN
  rw[heL,hN,map_mul,map_mul,mul_assoc] at hV
  exact hV
 have hhL:active L' 2:=(low_factor (by rwa[←heL])
  (show K*L'≠0 from fun h=>hnL (by rw[←map_mul,h,map_zero]))).2
 have hx:=numerator_formula hf₁ hu hv
 rw[hN] at hx
 unfold F at hfast
 rw[hN] at hfast
 have hwide:(P*R).totalDegree+10≤K.totalDegree+18 →
   WeightCap (fun _:Coord=>1) (1+(K.totalDegree+18)) (K*N):=by
  intro hq
  have hspeed:(swift d₀ L F).Small (fun _=>1) (K.totalDegree+18):=
   fast_size hf₁ hn hu hv ha₁ hb₁ hc₁ (WeightCap.of_total le_rfl)
    (by change 2*1≤b;omega) (by decide:1+0=1)
    (by change (P*R).totalDegree+(b-2*1)+0≤_;clear * - h12 hq; omega) (by change 1≤_;omega)
    (by rw[weighed_singleton];exact hdeg.trans (degreeOf_le_totalDegree Δ 2)) (after_one 3)
  change F=K*N at hN
  rw[hN] at hspeed
  simpa only[swift,ite_true] using hspeed.velocity 3
 obtain⟨_,_,hCt⟩:=quad_ranges hslope Dp
 obtain⟨h₁,h₂⟩:=ClearRate.cut_edge hA (Finset.sup_le_iff.mpr hb') (show Δ=B^2-A*C₀ from rfl) hd₁
  (total_of_cap ha₁) (total_of_cap hb₁) hc₁ hbl ha₀ hn hK hj hj' hf₁ hl' hx h12 hCt hTilt hwide ha hpr hfast
 refine⟨L',N,2*b-6,3,⟨hhL,h₁,h₂,?_,rapid_contact hp hH hf hv'⟩,Or.inr ⟨rfl,rfl⟩⟩
 intro x hx₁ hx₂ hx₃
 have h:eval x L≠0:=rapid_nonzero hf₁ he x hx₁ hx₂ hx₃
 rw[heL,map_mul] at h
 exact right_ne_zero_of_mul h
end
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
local notation "SS" => (MvPolynomial.X 2 : MvPolynomial Coord E)
local notation "pd" => MvPolynomial.pderiv
variable {R:MvPolynomial Coord E}
variable {U₂ V₂:MvPolynomial Coord E}
theorem quad_active7 [CharP E 2130706433] (hw:WeightCap Fin.val 7 H) (hb:H.totalDegree≤39):
  active (pd 3 (pd 3 H)) 1∧active (middle H) 2∧active (rootPart H) 2:=by
 obtain⟨h₁,h₂,h₃⟩:=quad_ranges hw Dp
 obtain⟨h₄,h₅,h₆⟩:=quad_ranges (WeightCap.of_total hb) Dp
 have ha:active (pd 3 (pd 3 H)) 1:=active_of_cap h₁
 have hb':active (middle H) 2:=by
  apply derivative_axis (lt_of_le_of_lt ((degreeOf_le_totalDegree _ _).trans (total_of_cap h₅)) Dp)
  rw[middle,map_sub,pderiv_mul,ha.silent (show(1:Coord)<3 by decide)]
  simp
 refine⟨ha,hb',derivative_axis (lt_of_le_of_lt
  ((degreeOf_le_totalDegree _ _).trans (total_of_cap h₆)) Dp) ?_⟩
 simp only[rootPart,map_sub,map_add,pderiv_mul,hb'.silent (show(2:Coord)<3 by decide),
  ha.silent (show(1:Coord)<3 by decide),pderiv_X_self]
 unfold middle
 ring
theorem Flow.clear_transport7 (hp:Banner.principal φ H) (hφ:Fractions φ.toRingHom)
  (hH:φ (pd 3 H)≠0) (hf:Flow φ d₀ D₀) (hz:D₀ z=0)
  (ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (ha:active A₀ 1) (hb:active B₁ 2) (hΔ:active Δ 2)
  (hg:φ G≠0) (h₁:(φ G)^2=φ Δ) (h₂:G=A₀*TT+B₁):
  ∃Q:MvPolynomial Coord E,active Q 1∧Q≠0∧Δ∣(A₀*pathD d₀ Δ-B₁*pd 2 Δ)^2*Q:=by
 have hw:active (A₀*pathD d₀ Δ-B₁*pd 2 Δ) 2:=kept_iff.mp
  ((kept_iff.mpr (mult_active (ha.weaken Dp) hΔ.shifted)).sub
   (kept_iff.mpr (mult_active hb (active_pd hΔ))))
 have hb':active (A₀+A₀) 2:=
  kept_iff.mp ((kept_iff.mpr (ha.weaken Dp)).add (kept_iff.mpr (ha.weaken Dp)))
 have hc':active (-(pd 2 Δ)) 2:=
  kept_iff.mp ((kept_iff.mpr (active_pd hΔ)).neg)
 apply hf.clear_square hp hφ hH hz ht hs hg hΔ hw (floor_active φ hb') (floor_active φ hc') h₁
 have hv:=congrArg D₀ h₁
 rw[sq,D₀.leibniz,smul_eq_mul,hf.short_chain hΔ] at hv
 rw[map_sub,map_mul,map_mul,map_add,map_neg]
 have hg':=congrArg φ h₂
 rw[map_add,map_mul] at hg'
 linear_combination -φ A₀*hv+φ (pd 2 Δ)*hg'
theorem Flow.velocity7 (hf:Flow φ d₀ D₀)
  (ha:active A₀ 1) (hA:φ A₀≠0) (hb:active B₁ 2) (hΔ:active Δ 2)
  (h₁:φ G^2=φ Δ) (h₂:G=A₀*TT+B₁)
  (hg:φ G≠0) (h₃:Δ=B₁^2-A₀*C₁)
  (he:Δ=P*(R*Q))
  (hu:U₂*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ)
  (hv:Q*V₂=pathD d₀ Δ*B₁-pd 2 Δ*C₁):
  φ (numerator d₀ A₀ B₁ R P U₂ V₂)=φ (2*A₀*(P*R))*D₀ (φ TT):=by
 have hn:φ Δ≠0:=h₁ ▸ pow_ne_zero 2 hg
 have hnQ:φ Q≠0:=fun h=>hn (by rw[he,map_mul,map_mul,h,mul_zero,mul_zero])
 have hr:φ (headRise d₀ A₀ B₁)=D₀ (φ G)-φ A₀*D₀ (φ TT):=by
  rw[h₂,map_add,map_mul,map_add,D₀.leibniz,smul_eq_mul,smul_eq_mul,
   hf.short_chain (ha.weaken Dp),hf.short_chain hb,ha.silent (show(1:Coord)<2 by decide)]
  simp only[headRise,map_add,map_mul,map_zero]
  ring
 have h₅:=congrArg D₀ h₁
 rw[sq,D₀.leibniz,smul_eq_mul,hf.short_chain hΔ] at h₅
 apply mul_left_cancel₀ hnQ
 rw[←map_mul,numerator_formula he hu hv,←h₂,map_sub,map_sub,map_mul,map_mul,
  map_mul,map_mul,hr]
 have h₆:Q*(2*A₀*(P*R))=2*A₀*Δ:=by rw[he];ring
 rw[←mul_assoc (φ Q),←map_mul φ Q,h₆,map_mul,map_mul]
 have h₂':=congrArg φ h₂
 rw[map_add,map_mul] at h₂'
 have h₃':=congrArg φ h₃
 rw[map_sub,map_pow,map_mul] at h₃'
 have h₇:φ (B₁*TT+C₁)= -φ G*φ TT:=by
  apply mul_left_cancel₀ hA
  rw[map_add,map_mul]
  linear_combination h₁+h₃'-(φ G+φ B₁)*h₂'
 rw[h₇,show φ 2=2 by rw[map_ofNat]]
 linear_combination -φ G*h₅+2*D₀ (φ G)*h₁
theorem width_seven_degree [CharP E 2130706433] (hn:H≠0)
  (hw:Banner.width H=7) (ha:active (pd 3 (pd 3 H)) 1)
  (hy:WeightCap Fin.val 7 (rootPart H)):
  4≤(middle H^2-pd 3 (pd 3 H)*rootPart H).degreeOf 2:=by
 obtain⟨x,hx,he⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>Finsupp.weight Banner.scale y)
 have htail:Banner.tail x=7:=he.symm.trans hw
 rw[Banner.tail_eq] at htail
 have hhead:Finsupp.single 3 1≤x:=Finsupp.single_le_iff.mpr (by clear * - htail; omega)
 obtain⟨ν,rfl⟩:=exists_add_of_le hhead
 rw[add_comm] at hx
 simp only[Finsupp.add_apply,Finsupp.single_eq_same,
  Finsupp.single_eq_of_ne (by decide:(2:Coord)≠3)] at htail
 have hv:ν∈(pd 3 H).support:=by
  rw[MvPolynomial.mem_support_iff,coeff_pderiv]
  refine mul_ne_zero (mem_support_iff.mp hx) ?_
  rw[←Nat.cast_add_one,Ne,CharP.cast_eq_zero_iff E 2130706433]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by clear * - htail; omega)
 have hb:2≤(middle H).degreeOf 2:=by
  have h₁:=le_degreeOf_of_mem_support 2 hv
  have h₂:=degreeOf_add_le 2 (middle H) (pd 3 (pd 3 H)*TT)
  rw[middle,sub_add_cancel] at h₂
  have h₃:(pd 3 (pd 3 H)*TT).degreeOf 2≤0:=
   (degreeOf_mul_le ..).trans (by rw[low_two ha,degreeOf_X_of_ne Dp])
  unfold middle
  clear * - htail h₁ h₂ h₃; omega
 have hnb:middle H≠0:=by intro he;rw[he,degreeOf_zero] at hb;omega
 have hsq:(middle H*middle H).degreeOf 2=(middle H).degreeOf 2+(middle H).degreeOf 2:=degreeOf_mul_eq hnb hnb
 have hy':(rootPart H).weightedTotalDegree Fin.val≤7:=Finset.sup_le_iff.mpr hy
 have hl:(pd 3 (pd 3 H)*rootPart H).degreeOf 2≤3:=by
  have hx:=val_axis (rootPart H) 2
  change 2*(rootPart H).degreeOf 2≤_ at hx
  exact(degreeOf_mul_le ..).trans (by rw[low_two ha];clear * - hy' hx; omega)
 let R:=pd 3 (pd 3 H)*rootPart H
 have h₄:=degreeOf_add_le 2 (middle H^2-R) R
 rw[sub_add_cancel,sq] at h₄
 rw[sq]
 unfold R at h₄
 clear * - hb hsq hl h₄; omega
theorem Flow.quotients7 [CharP Φ 2130706433] [CharP E 2130706433]
  (hp:Banner.principal φ H) (hφ:Fractions φ.toRingHom) (hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2) (hg:G.degreeOf 3=1) (hg':φ G≠0)
  (hf:Flow φ d₀ D₀) (hz:D₀ z=0) (ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (ha:active A₀ 1) (ha':φ A₀≠0)
  (hb:active B₁ 2)
  (hΔ:active Δ 2) (hw:Δ.weightedTotalDegree Fin.val≤8) (hdeg:4≤Δ.degreeOf 2)
  (h₁:(φ G)^2=φ Δ) (h₂:G=A₀*TT+B₁)
  (h₃:Δ=B₁^2-A₀*C₁):
  ∃R P Q U V:MvPolynomial Coord E,R∣A₀∧Δ=P*(R*Q) ∧
   0<Q.degreeOf 2∧(P*R).weightedTotalDegree Fin.val≤2 ∧
   U*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ∧Q*V=pathD d₀ Δ*B₁-pd 2 Δ*C₁:=by
 obtain⟨W,hW,hnW,hsq⟩:=hf.clear_transport7 hp hφ hH hz ht hs ha hb hΔ hg' h₁ h₂
 have h₀:A₀≠0:=fun h=>ha' (by rw[h,map_zero])
 have hn:Δ≠0:=fun h=>pow_ne_zero 2 hg' (h₁.trans (by rw[h,map_zero]))
 obtain⟨R,P,Q,U,V,hr,hrel,he,hdiv,hu,hv⟩:=
  common_sheet (B₁:=B₁) (C₁:=C₁) (W:=W) (F₁:=pd 2 Δ) (L₁:=pathD d₀ Δ) h₀
   (by rwa[←h₃]) (by rwa[←h₃])
 rw[←h₃] at he
 have htop:P.degreeOf 2<(R*Q).degreeOf 2:=hf.half hp hφ hH hz ht hs hg'
  (by rwa[he]) hW hnW (h₁.trans (congrArg φ he.symm)) (quadratic_out hp hd hg) hdiv
 have hn':P*(R*Q)≠0:=he.symm ▸ hn
 have hrq:=right_ne_zero_of_mul hn'
 have hz':R.degreeOf 2=0:=by
  obtain⟨T,hT⟩:=hr
  have hh:=low_two ha
  rw[hT] at hh h₀
  rw[degreeOf_mul_eq (left_ne_zero_of_mul h₀) (right_ne_zero_of_mul h₀)] at hh
  omega
 rw[←he,degreeOf_mul_eq (left_ne_zero_of_mul hn') hrq] at hdeg
 have hQ:3≤Q.degreeOf 2:=by
  rw[degreeOf_mul_eq (left_ne_zero_of_mul hrq) (right_ne_zero_of_mul hrq),hz'] at htop hdeg
  omega
 refine⟨R,P,Q,U,V,hr,he.symm,by omega,?_,hu,hv⟩
 have h':=val_axis Q 2
 change 2*Q.degreeOf 2≤_ at h'
 rw[←he,←mul_assoc] at hw
 rw[←mul_assoc] at hn'
 rw[weightedTotalDegree_mul _ _ _ (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn')] at hw
 clear * - hw hQ h'; omega
theorem Flow.rapid7 [CharP Φ 2130706433] [CharP E 2130706433]
  (hp:Banner.principal φ H) (hφ:Fractions φ.toRingHom) (hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2) (ha₀:pd 3 (pd 3 H)≠0)
  (hf:Flow φ d₀ D₀) (hz:D₀ z=0) (ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (hw:WeightCap Fin.val 7 H) (hb:H.totalDegree≤b) (hw7:Banner.width H=7) (hbl:8≤b) (hbh:b≤39):
  ∃R V,Quick d₀ H R V (3*b-5) 4:=by
 let G:=pd 3 H
 let A:=pd 3 G
 let B:=middle H
 let C₀:=rootPart H
 let Δ:=B^2-A*C₀
 have he:Δ=G^2-A*(H+H):=by
  unfold Δ B A G C₀ rootPart middle
  ring
 have hh:φ H=0:=(hp _).mpr dvd_rfl
 have he':φ G^2=φ Δ:=by rw[he,map_sub,map_pow,map_mul,map_add,hh];ring
 have hg:G.degreeOf 3=1:=by
  have hl:=degree_if_partial ha₀
  have hu:=degreeOf_pderiv_le_sub_one 3 H
  unfold G;omega
 have hh':G=A*TT+B:=by unfold B A G middle;ring
 obtain⟨hA,hB,hC⟩:=quad_active7 hw (hb.trans (by omega))
 have hAn:φ A≠0:=low_ne hp hH (hA.weaken Dp) ha₀
 have hΔ:active Δ 2:=by
  rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
  exact kept_iff.mp ((kept_iff.mpr (mult_active hB hB)).sub
   (kept_iff.mpr (mult_active (hA.weaken Dp) hC)))
 have hn:Δ≠0:=fun h=>pow_ne_zero 2 hH (he'.trans (by rw[h,map_zero]))
 obtain⟨ha,hb',hc⟩:=quad_ranges hw Dp
 have hc':WeightCap Fin.val 8 Δ:=by
  rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
  exact(hb'.mul hb').sub (ha.mul hc)
 obtain⟨R,P,Q,U,V,hr,hf₁,hdq,hwp,hu,hv⟩:=hf.quotients7 hp hφ hH hd hg hH hz ht hs hA hAn hB
  hΔ (Finset.sup_le_iff.mpr hc') (width_seven_degree (fun h=>ha₀ (by rw[h,map_zero,map_zero])) hw7 hA hc) he' hh' rfl
 let L:=2*A*(P*R)
 let F:=numerator d₀ A B R P U V
 have hΔ₀:Δ=P*R*Q:=by rw[hf₁,mul_assoc]
 have hn':P*R*Q≠0:=hΔ₀ ▸ hn
 have hn₁:=left_ne_zero_of_mul hn'
 have hn₂:=right_ne_zero_of_mul hn'
 have hl:active (P*R) 2:=(low_factor (by rwa[←hΔ₀]) hn').1
 have hL:active L 2:=mult_active (mult_active
  (kept_iff.mp (by simpa only[map_ofNat] using WeightCap.const (w:=mask (2:Coord)) (2:E)))
  (hA.weaken Dp)) hl
 have hdeg:1≤Δ.degreeOf 2:=by rw[hΔ₀,degreeOf_mul_eq hn₁ hn₂];omega
 have hV:φ F=φ L*D₀ (φ TT):=hf.velocity7 hA hAn hB hΔ he' hh' hH rfl hf₁ hu hv
 refine⟨L,F,hL,?_,?_,rapid_nonzero hf₁ he,rapid_contact hp hH hf hV⟩
 · obtain⟨ha₁,hb₁,hc₁⟩:=quad_ranges (WeightCap.of_total hb) (show 2*1≤b by omega)
   have h₀:Δ.totalDegree≤2*b-2:=by
    apply total_of_cap
    rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
    exact((hb₁.mul hb₁).mono (by change b-1+(b-1)≤_;omega)).sub
     ((ha₁.mul hc₁).mono (by change b-2*1+b≤_;omega))
   have hpr:(P*R).totalDegree≤2*b-3:=by
    rw[hΔ₀,totalDegree_mul_of_isDomain hn₁ hn₂] at h₀
    have hh:=degreeOf_le_totalDegree Q 2
    omega
   exact fast_size hf₁ hn hu hv ha₁ hb₁ hc₁ (WeightCap.of_total hpr)
    (by change 2*1≤b;omega) (by decide:1+0=1)
    (by change 2*b-3+(b-2*1)+0≤_;omega) (by change 1≤_;omega)
    (by rw[weighed_singleton];exact hdeg.trans (degreeOf_le_totalDegree Δ 2)) (after_one 3)
 have hpr:WeightCap Fin.val 2 (P*R):=Finset.sup_le_iff.mp hwp
 exact fast_size hf₁ hn hu hv ha hb' hc hpr Dp (by decide:(2:Coord).val+1=(3:Coord).val)
  Dp Dp (by have:=val_bound Δ;change 2≤_;omega) (after_index 3)
end
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
local notation "SS" => (MvPolynomial.X 2 : MvPolynomial Coord E)
local notation "pd" => MvPolynomial.pderiv
variable {R:MvPolynomial Coord E}
variable {U₂ V₂ J₂:MvPolynomial Coord E}
namespace ClearRate
variable {F K₁ N₁ J:MvPolynomial Coord E}
local notation "cap" => WeightCap (fun _ : Coord => 1)
local notation "sl" => Bevel.slope
local notation "cost" => weightedTotalDegree Bevel.slope
theorem nC5p [CharP E 2130706433]
  (ha:active A₀ 0) (hB:B₁.weightedTotalDegree Fin.val≤3)
  (he:Δ=B₁^2-A₀*C₁) (hl:Δ.degreeOf 2=1)
  (hC:WeightCap sl 16 C₁):
  2*cost (pd 2 B₁)≤A₀.totalDegree+12 ∧
  cost (pd 2 Δ)≤ max (cost B₁+cost (pd 2 B₁)) (A₀.totalDegree+14):=by
 have h₀:=ha.silent (show(0:Coord)<2 by decide)
 have hc:pd 2 (pd 2 Δ)=0:=
  pderiv_eq_zero_of_degreeOf_eq_zero (by have:=degreeOf_pderiv_le_sub_one 2 Δ;omega)
 have hb':pd 2 (pd 2 B₁)=0:=
  pderiv_eq_zero_of_degreeOf_eq_zero (by
   have:=degreeOf_pderiv_le_sub_one 2 B₁;have:=val_bound B₁;omega)
 have hh:pd 2 Δ=2*B₁*pd 2 B₁-A₀*pd 2 C₁:=by
  rw[he,sq,map_sub,pderiv_mul,pderiv_mul,h₀];ring
 have ha₁:WeightCap sl A₀.totalDegree A₀:=Finset.sup_le_iff.mp (tilt_zero (univariate_degree ha)).le
 have ht:WeightCap sl 0 (2:MvPolynomial Coord E):=by
  simpa only[map_ofNat] using WeightCap.const (w:=sl) (2:E)
 have hb₁:WeightCap sl (cost B₁) B₁:=Finset.sup_le_iff.mp le_rfl
 constructor
 · have eq:2*(pd 2 B₁*pd 2 B₁)=A₀*pd 2 (pd 2 C₁):=by
    rw[he,sq,map_sub,pderiv_mul,pderiv_mul,h₀,zero_mul,zero_add,map_sub,
     map_add,pderiv_mul,pderiv_mul,pderiv_mul,h₀,hb'] at hc
    linear_combination hc
   by_cases hz:pd 2 B₁=0
   · simp[hz,weightedTotalDegree]
   have hv:WeightCap sl (A₀.totalDegree+12) (2*(pd 2 B₁*pd 2 B₁)):=by
    rw[eq]
    exact(ha₁.mul ((hC.pd 2).pd 2)).mono (by change _+(16-2-2)≤_;omega)
   have hdeg:cost (2*(pd 2 B₁*pd 2 B₁))≤_:=Finset.sup_le_iff.mpr hv
   rw[weightedTotalDegree_mul _ _ _ two (mul_ne_zero hz hz),weightedTotalDegree_mul _ _ _ hz hz] at hdeg
   omega
 · apply Finset.sup_le_iff.mpr
   rw[hh]
   have hv:WeightCap sl (cost (pd 2 B₁)) (pd 2 B₁):=Finset.sup_le_iff.mp le_rfl
   exact(((ht.mul hb₁).mul hv).mono (by omega)).sub
    ((ha₁.mul (hC.pd 2)).mono (by change A₀.totalDegree+(16-2)≤_;omega))
theorem ni3m [CharP E 2130706433]
  (ha:active A₀ 0) (hB:B₁.weightedTotalDegree Fin.val≤3)
  (he:Δ=B₁^2-A₀*C₁) (hl:Δ.degreeOf 2=1)
  (hA:A₀.totalDegree≤b-2) (hb₁:B₁.totalDegree≤b-1)
  (hC:cap b C₁) (hb:8≤b) (hn:A₀≠0) (hΔ:Δ≠0)
  (h₀:A₀=K₁*J) (h₁:J.totalDegree+3≤Q.totalDegree)
  (h₂:J.totalDegree+2≤(pd 2 Q).totalDegree)
  (h₃:Δ=P*(R*Q)) (h₄:pd 2 Δ=P*(R*pd 2 Q))
  (hc:Q*(K₁*N₁)=pathD d₀ Δ*(A₀*TT+B₁)-pd 2 Δ*(B₁*TT+C₁)-2*Δ*headRise d₀ A₀ B₁)
  (h13:b=13) (hsC:WeightCap sl 16 C₁)
  (hT:(J.totalDegree+3≤(pd 2 Q).totalDegree∧J.totalDegree+4≤Q.totalDegree) ∨
   (pd 2 Δ).totalDegree+4≤cost (pd 2 Δ))
  (hN:(P*R).totalDegree+11≤K₁.totalDegree+20→cap (1+(K₁.totalDegree+20)) (K₁*N₁))
  (ha₀:WeightCap Fin.val 0 A₀) (hpr:WeightCap Fin.val 2 (P*R))
  (hf:(swift d₀ (2*A₀*(P*R)) (K₁*N₁)).Small Fin.val 3):
  (swift d₀ (2*J*(P*R)) N₁).Small (fun _=>1) (2*b-6) ∧
  (swift d₀ (2*J*(P*R)) N₁).Small Fin.val 3:=by
 have hn':K₁*J≠0:=by rwa[←h₀]
 have hk:=left_ne_zero_of_mul hn'
 have hj:=right_ne_zero_of_mul hn'
 have h₅:A₀.totalDegree=K₁.totalDegree+J.totalDegree:=by rw[h₀,totalDegree_mul_of_isDomain hk hj]
 rw[←mul_assoc] at h₃ h₄
 have hh:P*R*Q≠0:=by rwa[←h₃]
 have hq:=right_ne_zero_of_mul hh
 have hp:=left_ne_zero_of_mul hh
 have hh':P*R*pd 2 Q≠0:=by
  rw[←h₄];exact partial_drop (by omega) (by omega)
 have he₁:Δ.totalDegree=(P*R).totalDegree+Q.totalDegree:=by
  rw[h₃,totalDegree_mul_of_isDomain hp hq]
 have he₂:(pd 2 Δ).totalDegree=(P*R).totalDegree+(pd 2 Q).totalDegree:=by
  rw[h₄,totalDegree_mul_of_isDomain hp (right_ne_zero_of_mul hh')]
 have hval:Δ.totalDegree≤2*b-2:=by
  apply total_of_cap
  rw[he,sq]
  exact(((WeightCap.of_total hb₁).mul (WeightCap.of_total hb₁)).mono (by clear * - h13 hT hN; omega)).sub
   (((WeightCap.of_total hA).mul hC).mono (by clear * - h13 hT hN; omega))
 have hnum:cap (1+(2*b-6)) N₁∧J.totalDegree+(P*R).totalDegree≤2*b-6:=by
  by_cases hh':(P*R).totalDegree+11≤K₁.totalDegree+20
  · refine⟨?_,by clear * - hA h13 hT hN h₅ he₁ hval hh'; omega⟩
    apply weight_cancel hk
    rw[weighed_singleton]
    exact(hN hh').mono (by clear * - h13; omega)
  obtain⟨ht,hu,hv⟩:=first_bounds ha hB he hl hC hb
  obtain⟨hz₀,hz₁⟩:=nC5p ha hB he hl hsC
  have hz₂:=(tilt_bounds B₁).2
  have hₐ:A₀.totalDegree+4≤Q.totalDegree+K₁.totalDegree:=by clear * - hB h₁ h₂ h13 hT hN h₅ he₁ he₂ hh' ht hu hv hz₀ hz₁ hz₂; omega
  have hᵦ:max A₀.totalDegree (pd 2 B₁).totalDegree+B₁.totalDegree+b ≤
    Q.totalDegree+K₁.totalDegree+(1+(2*b-6)):=by clear * - hB h₂ h13 hT hN h₅ he₁ he₂ hval hh' ht hu hv hz₀ hz₁ hz₂ hₐ; omega
  exact⟨lower_edge ha hB he hl hA hb₁ hC hb hk hq hₐ hᵦ hc,by clear * - hB h13 h₅ he₁ hval hh' hz₀ hz₂ hₐ hᵦ; omega⟩
 constructor
 · have hJ:=WeightCap.of_total (le_rfl:J.totalDegree≤_)
   have hP:=WeightCap.of_total (le_rfl:(P*R).totalDegree≤_)
   exact swift_small d₀ ((two_cap.mul hJ).mul hP)
    hnum.1
    (by omega) (by change 1≤_;clear * - h13; omega) (after_one 3)
 have hJ:WeightCap Fin.val 0 J:=by
  rw[h₀] at ha₀
  exact weight_cancel hk (ha₀.mono (Nat.zero_le _))
 have hV:WeightCap Fin.val (Fin.val (3:Coord)+3) (K₁*N₁):=by
  simpa only[swift,ite_true] using hf.velocity 3
 have htwo:WeightCap Fin.val 0 (2:MvPolynomial Coord E):=by
  simpa only[map_ofNat] using WeightCap.const (w:=Fin.val) (2:E)
 exact swift_small d₀ ((htwo.mul hJ).mul hpr)
  (weight_cancel hk (hV.mono (Nat.le_add_left _ _))) Dp Dp (after_index 3)
theorem ni3n [CharP E 2130706433] (ha:active A₀ 0) (hn:A₀≠0)
  (hB:B₁.weightedTotalDegree Fin.val≤3) (he:Δ=B₁^2-A₀*C₁)
  (hr:R∣A₀) (hrel:Δ=P*(R*Q)) (hΔ:Δ≠0) (hact:active Δ 2) (hw:Δ.weightedTotalDegree Fin.val≤6)
  (hQ:0<Q.degreeOf 2) (hwP:P.weightedTotalDegree Fin.val≤1)
  (hu:U₂*(R*Q)=A₀*pathD d₀ Δ-B₁*pd 2 Δ)
  (hv:Q*V₂=pathD d₀ Δ*B₁-pd 2 Δ*C₁)
  (hB₁:B₁.totalDegree≤12) (hC:cap 13 C₁) (hD:Δ.totalDegree≤24):
  ∃J K U:MvPolynomial Coord E,A₀=K*J ∧
   numerator d₀ A₀ B₁ R P U₂ V₂=K*U∧(P*R).totalDegree≤K.totalDegree+22:=by
 have hΔ':Δ=P*R*Q:=by rw[hrel,mul_assoc]
 have hpn:P*R*Q≠0:=by rwa[←hΔ']
 rw[hΔ',totalDegree_mul_of_isDomain (left_ne_zero_of_mul hpn) (right_ne_zero_of_mul hpn)] at hD
 by_cases hq:2≤Q.totalDegree
 · exact⟨A₀,1,_,(one_mul _).symm,(one_mul _).symm,by omega⟩
 have hqv:=degreeOf_le_totalDegree Q 2
 have hpd:=val_bound P
 have hPQ:P*(R*Q)≠0:=by rwa[←hrel]
 have hRQ:=right_ne_zero_of_mul hPQ
 have hR:=left_ne_zero_of_mul hRQ
 have h₂:R.degreeOf 2=0:=low_dvd ha hn hr _ Dp
 have hl:Δ.degreeOf 2=1:=by
  rw[hrel,degreeOf_mul_eq (left_ne_zero_of_mul hPQ) hRQ,
   degreeOf_mul_eq hR (right_ne_zero_of_mul hRQ)]
  omega
 have h₂':P.degreeOf 2=0:=by omega
 have hlead:pd 2 Δ=P*(R*pd 2 Q):=by
  rw[hrel,pderiv_mul,pderiv_mul,pderiv_eq_zero_of_degreeOf_eq_zero h₂',
   pderiv_eq_zero_of_degreeOf_eq_zero h₂,zero_mul,zero_add,zero_mul,zero_add]
 have hne:pd 2 Δ≠0:=partial_drop (by omega) (by omega)
 let N:=numerator d₀ A₀ B₁ R P U₂ V₂
 have hadd:A₀∣pd 2 Q*N:=by
  apply clear hn ha hΔ he (lead_square ha hB he hl) _ (numerator_formula hrel hu hv)
  rw[hlead,hrel];unfold N;ring
 obtain⟨J,K,V,hA,hJ,hco⟩:=peel A₀ (pd 2 Q)
 have hk:K∣N:=by
  rw[hA,hJ,mul_assoc] at hadd
  rw[hA] at hn
  exact hco.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left (left_ne_zero_of_mul hn)).mp hadd)
 obtain⟨U,hU⟩:=hk
 refine⟨J,K,U,(hA.trans (mul_comm ..)),hU,?_⟩
 rw[hlead] at hne
 have hlead':=right_ne_zero_of_mul hne
 have hnot:=right_ne_zero_of_mul hlead'
 have hnot':J*V≠0:=by rwa[←hJ]
 have hstep:(pd 2 Q).totalDegree+1≤Q.totalDegree:=by
  obtain⟨x,hx,he⟩:=(pd 2 Q).support.exists_mem_eq_sup (support_nonempty.mpr hnot) Finsupp.degree
  have hy:=mem_support_iff.mp hx
  rw[coeff_pderiv] at hy
  have hz:=le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hy))
  change Finsupp.degree (x+Finsupp.single (2:Coord) 1)≤Q.totalDegree at hz
  rw[map_add Finsupp.degree,Finsupp.degree_single] at hz
  exact(Nat.add_le_add_right he.le 1).trans hz
 have hj:J.totalDegree=0:=by
  rw[hJ,totalDegree_mul_of_isDomain (left_ne_zero_of_mul hnot') (right_ne_zero_of_mul hnot')] at hstep
  omega
 have hAK:A₀.totalDegree=K.totalDegree:=by
  rw[hA] at hn ⊢
  rw[totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),hj,zero_add]
 by_cases hka:1≤K.totalDegree
 · clear * - hQ hD hq hqv hka; omega
 obtain⟨ht,hu₀,_⟩:=first_bounds ha hB he hl hC Dp
 rw[hlead,←mul_assoc,totalDegree_mul_of_isDomain (left_ne_zero_of_mul hpn) hnot] at hu₀
 clear * - hQ hB₁ hq hqv hstep hAK hka ht hu₀; omega
end ClearRate
set_option maxHeartbeats 3200000 in
theorem Flow.edge13 [CharP Φ 2130706433] [CharP E 2130706433]
  (hp:Banner.principal φ H) (hφ:Fractions φ.toRingHom) (hH:φ (pd 3 H)≠0)
  (hd:H.degreeOf 3=2) (ha₀:pd 3 (pd 3 H)≠0)
  (hf:Flow φ d₀ D₀) (hz:D₀ z=0) (ht:Transcendental (base φ 2) z)
  (hs:axis φ 2∈IntermediateField.adjoin (base φ 2) {z})
  (hw:WeightCap Fin.val 6 H) (hb:H.totalDegree≤b) (hbl:8≤b) (hbh:b≤39)
  (h13:b=13) (hslope:WeightCap Bevel.slope 16 H)
  (hsmall:(middle H^2-pd 3 (pd 3 H)*rootPart H).degreeOf 2≤2):
  ∃R V s t,Quick d₀ H R V s t∧((s=3*b-6∧t=2)∨(s=2*b-6∧t=3)):=by
 let G:=pd 3 H
 let A:=pd 3 G
 let B:=middle H
 let C₀:=rootPart H
 let Δ:=B^2-A*C₀
 have he:Δ=G^2-A*(H+H):=by
  unfold Δ B A G C₀ rootPart middle
  ring
 have hh:φ H=0:=(hp _).mpr dvd_rfl
 have he':φ G^2=φ Δ:=by rw[he,map_sub,map_pow,map_mul,map_add,hh];ring
 have hg:G.degreeOf 3=1:=by
  have hl:=degree_if_partial ha₀
  have hu:=degreeOf_pderiv_le_sub_one 3 H
  unfold G;omega
 have hh':G=A*TT+B:=by unfold B A G middle;ring
 obtain⟨hA,hB,hC⟩:=quad_active hw (hb.trans (by omega))
 have hAn:φ A≠0:=low_ne hp hH (hA.weaken Dp) ha₀
 have hΔ:active Δ 2:=by
  rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
  exact kept_iff.mp ((kept_iff.mpr (mult_active hB hB)).sub
   (kept_iff.mpr (mult_active (hA.weaken Dp) hC)))
 have hn:Δ≠0:=fun h=>pow_ne_zero 2 hH (he'.trans (by rw[h,map_zero]))
 obtain⟨ha,hb',hc⟩:=quad_ranges hw Dp
 have hc':WeightCap Fin.val 6 Δ:=by
  rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
  exact(hb'.mul hb').sub (ha.mul hc)
 obtain⟨R,P,Q,U,V,hr,hf₁,hdq,hwp,hsq,htop,hu,hv⟩:=hf.priced_quotients hp hφ hH hd hg hH hz ht hs hA hAn hB
  (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' rfl
 let L:=2*A*(P*R)
 let F:=numerator d₀ A B R P U V
 have hΔ₀:Δ=P*R*Q:=by rw[hf₁,mul_assoc]
 have hn':P*R*Q≠0:=hΔ₀ ▸ hn
 have hn₁:=left_ne_zero_of_mul hn'
 have hn₂:=right_ne_zero_of_mul hn'
 have hl:active (P*R) 2:=(low_factor (by rwa[←hΔ₀]) hn').1
 have hL:active L 2:=mult_active (mult_active
  (kept_iff.mp (by simpa only[map_ofNat] using WeightCap.const (w:=mask (2:Coord)) (2:E)))
  (hA.weaken Dp)) hl
 have hdeg:1≤Δ.degreeOf 2:=by rw[hΔ₀,degreeOf_mul_eq hn₁ hn₂];omega
 have hV:φ F=φ L*D₀ (φ TT):=hf.velocity hA hAn hB hΔ he' hh' hH rfl hf₁ hu hv
 obtain⟨ha₁,hb₁,hc₁⟩:=quad_ranges (WeightCap.of_total hb) (show 2*1≤b by omega)
 have hwr:R.weightedTotalDegree Fin.val=0:=by
  obtain⟨D,hD⟩:=hr
  have hh:=univariate_degree hA
  change A.weightedTotalDegree _=0 at hh
  have hnA:A≠0:=ha₀
  change A=R*D at hD
  rw[hD] at hh hnA
  rw[weightedTotalDegree_mul _ _ _ (left_ne_zero_of_mul hnA) (right_ne_zero_of_mul hnA)] at hh
  omega
 by_cases hw₁:P.weightedTotalDegree Fin.val≤1
 · have hpr:WeightCap Fin.val 1 (P*R):=
    (show WeightCap Fin.val 1 P from Finset.sup_le_iff.mp hw₁).mul
     (show WeightCap Fin.val 0 R from Finset.sup_le_iff.mp hwr.le)
   have hfast:(swift d₀ L F).Small Fin.val 2:=
    fast_size hf₁ hn hu hv ha hb' hc hpr Dp (by decide:(2:Coord).val+1=(3:Coord).val)
    Dp Dp (by have:=val_bound Δ;change 2≤_;omega) (after_index 3)
   have hnA:A≠0:=ha₀
   have hx:=numerator_formula hf₁ hu hv
   have hd₀:Δ.totalDegree≤2*b-2:=by
    apply total_of_cap
    rw[show Δ=B*B-A*C₀ by unfold Δ;ring]
    exact((hb₁.mul hb₁).mono (by change b-1+(b-1)≤_;clear * - h13; omega)).sub
     ((ha₁.mul hc₁).mono (by change b-2*1+b≤_;clear * - h13; omega))
   have hd₁:A.totalDegree≤b-2:=total_of_cap ha₁
   obtain⟨J,K,N,hK,hN,hbound⟩:=ClearRate.ni3n hA hnA (Finset.sup_le_iff.mpr hb')
    (show Δ=B^2-A*C₀ from rfl) hr hf₁ hn hΔ (Finset.sup_le_iff.mpr hc') hdq hw₁ hu hv
    ((total_of_cap hb₁).trans (by change b-1≤12;omega)) (hc₁.mono (by omega)) (by clear * - h13 hd₀; omega)
   change A=K*J at hK
   have hnK:K*J≠0:=by rwa[←hK]
   have hk:=left_ne_zero_of_mul hnK
   have hj:=right_ne_zero_of_mul hnK
   have htotal:A.totalDegree=K.totalDegree+J.totalDegree:=by rw[hK,totalDegree_mul_of_isDomain hk hj]
   have hal:(P*R).totalDegree+Q.totalDegree≤2*b-2:=by
    rwa[hΔ₀,totalDegree_mul_of_isDomain hn₁ hn₂] at hd₀
   have htarget:(P*R).totalDegree+(b-2)≤K.totalDegree+(3*b-6):=by clear * - h13 hbound; omega
   have hspeed:(swift d₀ L F).Small (fun _=>1) (K.totalDegree+(3*b-6)):=
    fast_size hf₁ hn hu hv ha₁ hb₁ hc₁ (WeightCap.of_total le_rfl)
     (by change 2*1≤b;omega) (by decide:1+0=1)
     (by change (P*R).totalDegree+(b-2*1)+0≤_;omega) (by change 1≤_;clear * - h13; omega)
     (by rw[weighed_singleton];exact hdeg.trans (degreeOf_le_totalDegree Δ 2)) (after_one 3)
   let L':=2*J*(P*R)
   change A=K*J at hK
   have heL:L=K*L':=by unfold L L';rw[hK];ring
   have hnL:φ L≠0:=by
    have hhφ:φ (P*R)≠0:=low_ne hp hH hl hn₁
    have htwo:(2:Φ)≠0:=by
     rw[show(2:Φ)=(2:ℕ) by norm_num,Ne,CharP.cast_eq_zero_iff Φ 2130706433];decide
    unfold L;rw[map_mul,map_mul,map_ofNat]
    exact mul_ne_zero (mul_ne_zero htwo hAn) hhφ
   rw[heL,map_mul] at hnL
   have hvel:φ N=φ L'*D₀ (φ TT):=by
    apply mul_left_cancel₀ (left_ne_zero_of_mul hnL)
    change F=K*N at hN
    rw[heL,hN,map_mul,map_mul,mul_assoc] at hV
    exact hV
   have hhL:active L' 2:=(low_factor (by rwa[←heL])
    (show K*L'≠0 from fun h=>hnL (by rw[←map_mul,h,map_zero]))).2
   change F=K*N at hN
   rw[hN] at hspeed hfast
   refine⟨L',N,3*b-6,2,⟨hhL,?_,?_,?_,rapid_contact hp hH hf hvel⟩,Or.inl ⟨rfl,rfl⟩⟩
   · have hh:WeightCap (fun _:Coord=>1) (1+(K.totalDegree+(3*b-6))) (K*N):=by
      simpa only[swift,ite_true] using hspeed.velocity 3
     apply swift_small d₀ ((ClearRate.two_cap.mul (WeightCap.of_total (le_refl J.totalDegree))).mul
      (WeightCap.of_total (le_refl (P*R).totalDegree))) _ _ _ (after_one 3)
     · apply weight_cancel hk
       rw[weighed_singleton]
       exact hh.mono (by change 1+(K.totalDegree+(3*b-6))≤K.totalDegree+(1+(3*b-6));omega)
     · omega
     change 1≤_
     clear * - h13; omega
   · have hJ:WeightCap Fin.val 0 J:=by
      change WeightCap Fin.val 0 A at ha
      rw[hK] at ha
      exact weight_cancel hk (ha.mono (Nat.zero_le _))
     have hV:WeightCap Fin.val (Fin.val (3:Coord)+2) (K*N):=by
      simpa only[swift,ite_true] using hfast.velocity 3
     have htwo:WeightCap Fin.val 0 (2:MvPolynomial Coord E):=by
      simpa only[map_ofNat] using WeightCap.const (w:=Fin.val) (2:E)
     exact swift_small d₀ ((htwo.mul hJ).mul hpr)
      (weight_cancel hk (hV.mono (Nat.le_add_left _ _))) Dp Dp (after_index 3)
   intro x hx₁ hx₂ hx₃
   have h:eval x L≠0:=rapid_nonzero hf₁ he x hx₁ hx₂ hx₃
   rw[heL,map_mul] at h
   exact right_ne_zero_of_mul h
 have hd₁:Δ.degreeOf 2=1:=by
  change Δ.degreeOf 2≤2 at hsmall
  by_contra he₂
  exact hw₁ (Conic.quadratic_price hp hφ hH hd hg hf hz ht hs hA hAn hB
   (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' hf₁ hn htop hsq (by omega))
 have hpd:=hf.linear_case hp hφ hH hd hg hz ht hs hA hAn hB
  (Finset.sup_le_iff.mpr hb') hΔ (Finset.sup_le_iff.mpr hc') he' hh' hd₁
 obtain⟨J,K,N,hK,hN,hj,hj',hl',hTilt⟩:=
  ClearRate.shorten_edge hA (show A≠0 from ha₀) (Finset.sup_le_iff.mpr hb') (show Δ=B^2-A*C₀ from rfl)
  hr hf₁ hn hΔ (Finset.sup_le_iff.mpr hc') hsq hdq hu hv hd₁ hpd (by omega)
 have hpr:WeightCap Fin.val 2 (P*R):=
  (show WeightCap Fin.val 2 P from Finset.sup_le_iff.mp hwp).mul
   (show WeightCap Fin.val 0 R from Finset.sup_le_iff.mp hwr.le)
 have hfast:(swift d₀ L F).Small Fin.val 3:=
  fast_size hf₁ hn hu hv ha hb' hc hpr Dp (by decide:(2:Coord).val+1=(3:Coord).val)
  Dp Dp (by have:=val_bound Δ;change 2≤_;omega) (after_index 3)
 let L':=2*J*(P*R)
 change A=K*J at hK
 have heL:L=K*L':=by unfold L L';rw[hK];ring
 have hnL:φ L≠0:=by
  have hhφ:φ (P*R)≠0:=low_ne hp hH hl hn₁
  have htwo:(2:Φ)≠0:=by
   rw[show(2:Φ)=(2:ℕ) by norm_num,Ne,CharP.cast_eq_zero_iff Φ 2130706433];decide
  unfold L;rw[map_mul,map_mul,map_ofNat]
  exact mul_ne_zero (mul_ne_zero htwo hAn) hhφ
 rw[heL,map_mul] at hnL
 have hv':φ N=φ L'*D₀ (φ TT):=by
  apply mul_left_cancel₀ (left_ne_zero_of_mul hnL)
  change F=K*N at hN
  rw[heL,hN,map_mul,map_mul,mul_assoc] at hV
  exact hV
 have hhL:active L' 2:=(low_factor (by rwa[←heL])
  (show K*L'≠0 from fun h=>hnL (by rw[←map_mul,h,map_zero]))).2
 have hx:=numerator_formula hf₁ hu hv
 rw[hN] at hx
 unfold F at hfast
 rw[hN] at hfast
 have hwide:(P*R).totalDegree+11≤K.totalDegree+20 →
   WeightCap (fun _:Coord=>1) (1+(K.totalDegree+20)) (K*N):=by
  intro hq
  have hspeed:(swift d₀ L F).Small (fun _=>1) (K.totalDegree+20):=
   fast_size hf₁ hn hu hv ha₁ hb₁ hc₁ (WeightCap.of_total le_rfl)
    (by change 2*1≤b;omega) (by decide:1+0=1)
    (by change (P*R).totalDegree+(b-2*1)+0≤_;clear * - h13 hq; omega) (by change 1≤_;omega)
    (by rw[weighed_singleton];exact hdeg.trans (degreeOf_le_totalDegree Δ 2)) (after_one 3)
  change F=K*N at hN
  rw[hN] at hspeed
  simpa only[swift,ite_true] using hspeed.velocity 3
 obtain⟨_,_,hCt⟩:=quad_ranges hslope Dp
 obtain⟨h₁,h₂⟩:=ClearRate.ni3m hA (Finset.sup_le_iff.mpr hb') (show Δ=B^2-A*C₀ from rfl) hd₁
  (total_of_cap ha₁) (total_of_cap hb₁) hc₁ hbl ha₀ hn hK hj hj' hf₁ hl' hx h13 hCt hTilt hwide ha hpr hfast
 refine⟨L',N,2*b-6,3,⟨hhL,h₁,h₂,?_,rapid_contact hp hH hf hv'⟩,Or.inr ⟨rfl,rfl⟩⟩
 intro x hx₁ hx₂ hx₃
 have h:eval x L≠0:=rapid_nonzero hf₁ he x hx₁ hx₂ hx₃
 rw[heL,map_mul] at h
 exact right_ne_zero_of_mul h
end
end Aster71.Plane
end
end
section
/-! The quadratic conjugate over the first three coordinates. -/
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n r t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace Flux18
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
structure Frame(φ:MvPolynomial Coord E →ₐ[E] Φ) (H G A B Δ:Script):Prop where
 ker:Banner.principal φ H
 frac:Fractions φ.toRingHom
 sep:φ (pd 3 H)≠0
 top:H.degreeOf 3=2
 linear:G.degreeOf 3=1
 nz:φ G≠0
 coeff:active A 1
 coeffnz:φ A≠0
 mid:active B 2
 disc:active Δ 2
 sq:φ G^2=φ Δ
 form:G=A*TT+B
def Twins(φ:MvPolynomial Coord E →ₐ[E] Φ)(G:Script)(x y:Φ):Prop:=
 ∃a b d:Φ,a∈floorRing φ∧b∈floorRing φ∧d∈floorRing φ∧d≠0 ∧
  x*d=a+b*φ G∧y*d=a-b*φ G
variable(h:Frame φ H G A B Δ)
theorem self_twins(hx:x∈floorRing φ)(G:Script):Twins φ G x x:=
 ⟨x,0,1,hx,zero_mem _,one_mem _,one_ne_zero,by simp,by simp⟩
theorem flip_twins(φ:MvPolynomial Coord E →ₐ[E] Φ)(G:Script):
  Twins φ G (φ G) (-φ G):=
 ⟨0,1,1,zero_mem _,one_mem _,one_mem _,one_ne_zero,by simp,by simp⟩
namespace Twins
theorem symm(hx:Twins φ G x y):Twins φ G y x:=by
 obtain⟨a,b,d,ha,hb,hd,hn,h₁,h₂⟩:=hx
 exact⟨a,-b,d,ha,neg_mem hb,hd,hn,by rw[h₂];ring,by rw[h₁];ring⟩
theorem add(hx:Twins φ G x y)(hz:Twins φ G z w):Twins φ G (x+z) (y+w):=by
 obtain⟨a,b,d,ha,hb,hd,hn,h₁,h₂⟩:=hx
 obtain⟨p,q,r,hp,hq,hr,hn',h₃,h₄⟩:=hz
 refine⟨a*r+p*d,b*r+q*d,d*r,add_mem (mul_mem ha hr) (mul_mem hp hd),
  add_mem (mul_mem hb hr) (mul_mem hq hd),mul_mem hd hr,mul_ne_zero hn hn',?_,?_⟩
 · linear_combination r*h₁+d*h₃
 linear_combination r*h₂+d*h₄
include h
theorem unique(hx:Twins φ G x y)(hz:Twins φ G x z):y=z:=by
 obtain⟨a,b,d,ha,hb,hd,hn,h₁,h₂⟩:=hx
 obtain⟨p,q,r,hp,hq,hr,hn',h₃,h₄⟩:=hz
 have hf:=disjoint_pair h.ker h.top h.linear
  (sub_mem (mul_mem hb hr) (mul_mem hq hd)) (sub_mem (mul_mem ha hr) (mul_mem hp hd))
  (by linear_combination d*h₃-r*h₁)
 apply mul_right_cancel₀ (mul_ne_zero hn hn')
 linear_combination r*h₂-d*h₄+hf.2-φ G*hf.1
theorem mul(hx:Twins φ G x y)(hz:Twins φ G z w):Twins φ G (x*z) (y*w):=by
 obtain⟨a,b,d,ha,hb,hd,hn,h₁,h₂⟩:=hx
 obtain⟨p,q,r,hp,hq,hr,hn',h₃,h₄⟩:=hz
 refine⟨a*p+b*q*φ Δ,a*q+b*p,d*r,add_mem (mul_mem ha hp)
  (mul_mem (mul_mem hb hq) (floor_active φ h.disc)),add_mem (mul_mem ha hq) (mul_mem hb hp),
  mul_mem hd hr,mul_ne_zero hn hn',?_,?_⟩
 · rw[mul_mul_mul_comm,h₁,h₃,←h.sq];ring
 rw[mul_mul_mul_comm,h₂,h₄,←h.sq];ring
theorem inv(hx:Twins φ G x y):Twins φ G x⁻¹ y⁻¹:=by
 by_cases hn:x=0
 · subst x
   have hy:y=0:=unique h hx (self_twins (zero_mem _) G)
   rw[hy,inv_zero]
   exact self_twins (zero_mem _) _
 have hy:y≠0:=fun he=>hn (unique h (he ▸ hx.symm:Twins φ G 0 x)
  (self_twins (zero_mem _) G))
 obtain⟨a,b,d,ha,hb,hd,hd',h₁,h₂⟩:=hx
 have eq:a*a-b*b*φ Δ=(x*d)*(y*d):=by rw[h₁,h₂,←h.sq];ring
 refine⟨a*d,-(b*d),a*a-b*b*φ Δ,mul_mem ha hd,neg_mem (mul_mem hb hd),
  sub_mem (mul_mem ha ha) (mul_mem (mul_mem hb hb) (floor_active φ h.disc)),
  by rw[eq];exact mul_ne_zero (mul_ne_zero hn hd') (mul_ne_zero hy hd'),?_,?_⟩
 · rw[eq,←mul_assoc,←mul_assoc x⁻¹ x d,inv_mul_cancel₀ hn,one_mul,h₂];ring
 rw[eq,mul_comm (x*d),←mul_assoc,←mul_assoc y⁻¹ y d,inv_mul_cancel₀ hy,one_mul,h₁];ring
end Twins
namespace Frame
include h
theorem lift(x:Φ):∃y,Twins φ G x y:=by
 have ht (i:Coord):∃y,Twins φ G (axis φ i) y:=by
  by_cases hi:i=3
  · subst i
    have ha:=self_twins (floor_active φ (h.coeff.weaken (by decide:(1:Coord)≤2))) G
    have hb:=self_twins (neg_mem (floor_active φ h.mid)) G
    have hz:=Twins.mul h ((flip_twins φ G).add hb) (Twins.inv h ha)
    have hv:(φ G + -φ B)*(φ A)⁻¹=axis φ 3:=by
     rw[h.form,map_add,map_mul,add_neg_cancel_right,axis,mul_comm (φ A),mul_assoc,
      mul_inv_cancel₀ h.coeffnz,mul_one]
    rw[hv] at hz
    exact⟨_,hz⟩
  exact⟨_,self_twins (floor_axis φ (by omega:i≤2)) G⟩
 have hf (P:Script):∃y,Twins φ G (φ P) y:=by
  induction P using MvPolynomial.induction_on with
  | C e=>exact⟨_,self_twins (floor_active φ (kept_iff.mp (WeightCap.const e))) _⟩
  | add P Q hP hQ=>
   obtain⟨_,hp⟩:=hP
   obtain⟨_,hq⟩:=hQ
   rw[map_add]
   exact⟨_,hp.add hq⟩
  | mul_X P i ih=>
   obtain⟨_,hp⟩:=ih
   obtain⟨_,hq⟩:=ht i
   rw[map_mul]
   exact⟨_,Twins.mul h hp hq⟩
 obtain⟨P,Q,hq,hx⟩:=h.frac x
 obtain⟨_,hp⟩:=hf P
 obtain⟨_,hq'⟩:=hf Q
 have he:=Twins.mul h hp (Twins.inv h hq')
 change φ P=x*φ Q at hx
 change φ Q≠0 at hq
 rw[hx,mul_assoc,mul_inv_cancel₀ hq,mul_one] at he
 exact⟨_,he⟩
def flip(h:Frame φ H G A B Δ):Φ →+* Φ where
 toFun x:=(h.lift x).choose
 map_zero':=Twins.unique h (h.lift 0).choose_spec (self_twins (zero_mem _) _)
 map_one':=Twins.unique h (h.lift 1).choose_spec (self_twins (one_mem _) _)
 map_add' x y:=Twins.unique h (h.lift _).choose_spec
  ((h.lift x).choose_spec.add (h.lift y).choose_spec)
 map_mul' x y:=Twins.unique h (h.lift _).choose_spec
  (Twins.mul h (h.lift x).choose_spec (h.lift y).choose_spec)
theorem flip_low(hx:x∈floorRing φ):h.flip x=x:=
 Twins.unique h (h.lift x).choose_spec (self_twins hx G)
theorem flip_axis(hP:active P 2):h.flip (φ P)=φ P:=
 h.flip_low (floor_active φ hP)
theorem flip_G:h.flip (φ G)= -φ G:=
 Twins.unique h (h.lift _).choose_spec (flip_twins φ G)
theorem flip_flip(x:Φ):h.flip (h.flip x)=x:=
 Twins.unique h (h.lift _).choose_spec (h.lift x).choose_spec.symm
theorem flip_mobius(ht:Transcendental Z z)
  (hgen:∀y,y∈IntermediateField.adjoin Z {z}):
  ∃a b c d:Φ,a∈Z∧b∈Z∧c∈Z∧d∈Z ∧
   h.flip z*(c*z+d)=a*z+b∧c*z+d≠0:=by
 have hw:h.flip (h.flip z)∈IntermediateField.adjoin Z {h.flip z}:=by
  refine IntermediateField.adjoin_induction (F:=Z)
   (motive:=fun y _=>h.flip y∈IntermediateField.adjoin Z {h.flip z})
   ?_ ?_ ?_ ?_ ?_ (hgen (h.flip z))
  · rintro _ rfl
    exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  · intro a
    rw[h.flip_low (floor_base (show algebraMap Z Φ a∈Z from a.property))]
    exact IntermediateField.algebraMap_mem _ _
  · intro a b _ _ ha hb
    rw[map_add];exact add_mem ha hb
  · intro a _ ha
    rw[map_inv₀];exact inv_mem ha
  intro a b _ _ ha hb
  rw[map_mul];exact mul_mem ha hb
 rw[h.flip_flip] at hw
 obtain⟨a,b,c,d,he,hn⟩:=mobius ht (hgen _) hw
 exact⟨a,b,c,d,a.property,b.property,c.property,d.property,he,hn⟩
end Frame
end Flux18
end Aster71.Plane
end
end
section
/-! Bounding the transverse conjugate difference via an ordinary-degree ribbon. -/
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n r t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace Flux18
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
def Low(n:ℕ)(P:Script):=active P 2∧P.totalDegree≤n
theorem Low.mono(hP:Low n P)(h:n≤m):Low m P:=⟨hP.1,hP.2.trans h⟩
theorem Low.add(hP:Low n P)(hQ:Low n Q):Low n (P+Q):=
 ⟨kept_iff.mp ((kept_iff.mpr hP.1).add (kept_iff.mpr hQ.1)),
  total_of_cap ((WeightCap.of_total hP.2).add (WeightCap.of_total hQ.2))⟩
theorem Low.neg(hP:Low n P):Low n (-P):=
 ⟨kept_iff.mp ((kept_iff.mpr hP.1).neg),total_of_cap (WeightCap.of_total hP.2).neg⟩
theorem Low.mul(hP:Low n P)(hQ:Low m Q):Low (n+m) (P*Q):=
 ⟨mult_active hP.1 hQ.1,total_of_cap ((WeightCap.of_total hP.2).mul (WeightCap.of_total hQ.2))⟩
theorem Low.zero:Low n (0:Script):=⟨kept_iff.mp WeightCap.zero,by simp⟩
theorem Low.one:Low n (1:Script):=⟨kept_iff.mp WeightCap.one,by simp⟩
theorem Low.const(c:E):Low n (MvPolynomial.C c:Script):=
 ⟨kept_iff.mp (WeightCap.const c),by simp⟩
def Short(φ:Script →ₐ[E] Φ)(G:Script)(n:ℕ)(x:Φ):=
 ∃P Q:Script,Low n P∧Low n Q∧x=φ P+φ Q*φ G
structure Size(A B Δ:Script) (b:ℕ):Prop where
 coeff:A.totalDegree+1≤b
 mid:B.totalDegree≤b
 disc:Δ.totalDegree≤2*b
variable(h:Frame φ H G A B Δ)(s:Size A B Δ b)
namespace Short
theorem plain(φ:Script →ₐ[E] Φ)(G:Script)(hp:Low n P):Short φ G n (φ P):=
 ⟨P,0,hp,Low.zero,by simp⟩
theorem zero:Short φ G n 0:=⟨0,0,Low.zero,Low.zero,by simp⟩
theorem add(hx:Short φ G n x)(hy:Short φ G n y):Short φ G n (x+y):=by
 obtain⟨P,Q,hP,hQ,rfl⟩:=hx
 obtain⟨U,V,hU,hV,rfl⟩:=hy
 exact⟨_,_,hP.add hU,hQ.add hV,by rw[map_add,map_add];ring⟩
theorem neg(hx:Short φ G n x):Short φ G n (-x):=by
 obtain⟨P,Q,hP,hQ,rfl⟩:=hx
 exact⟨_,_,hP.neg,hQ.neg,by rw[map_neg,map_neg];ring⟩
theorem cast(hx:Short φ G n x)(m:ℕ):Short φ G n (x*(m:Φ)):=by
 induction m with
 | zero=>rw[Nat.cast_zero,mul_zero];exact zero
 | succ m ih=>rw[Nat.cast_succ,mul_add,mul_one];exact ih.add hx
theorem sign(hx:Short φ G n x)(m:ℕ):Short φ G n ((-1:Φ)^m*x):=by
 induction m with
 | zero=>simpa
 | succ m ih=>rw[pow_succ',mul_assoc,neg_one_mul];exact ih.neg
theorem sum{ι:Type}{S:Finset ι}{f:ι→Φ}
  (hx:∀i∈S,Short φ G n (f i)):Short φ G n (∑i∈S,f i):=by
 induction S using Finset.cons_induction with
 | empty=>rw[Finset.sum_empty];exact zero
 | cons i S hi ih=>
  rw[Finset.sum_cons]
  simp only[Finset.forall_mem_cons] at hx
  exact hx.1.add (ih hx.2)
include h
theorem flip(hx:Short φ G n x):Short φ G n (h.flip x):=by
 obtain⟨P,Q,hP,hQ,rfl⟩:=hx
 exact⟨_,_,hP,hQ.neg,by rw[map_add,map_mul,h.flip_axis hP.1,h.flip_axis hQ.1,h.flip_G,map_neg];ring⟩
theorem fixed[CharP Φ 2130706433](hx:Short φ G n x)(he:h.flip x=x):
  ∃P:Script,Low n P∧φ P=x:=by
 obtain⟨P,Q,hP,hQ,rfl⟩:=hx
 rw[map_add,map_mul,h.flip_axis hP.1,h.flip_axis hQ.1,h.flip_G] at he
 have hn:(2:Φ)≠0:=by simpa using (CharP.cast_eq_zero_iff Φ 2130706433 2).not.mpr (by decide)
 refine⟨P,hP,mul_left_cancel₀ hn ?_⟩
 linear_combination he
include s
theorem mul(hx:Short φ G n x)(hy:Short φ G m y):
  Short φ G (n+m+2*b) (x*y):=by
 obtain⟨P,Q,hP,hQ,rfl⟩:=hx
 obtain⟨U,V,hU,hV,rfl⟩:=hy
 have hD:Low (2*b) Δ:=⟨h.disc,s.disc⟩
 refine⟨P*U+(Q*V)*Δ,P*V+Q*U,((hP.mul hU).mono (by omega)).add ((hQ.mul hV).mul hD),
  (((hP.mul hV).add (hQ.mul hU)).mono (by omega)),?_⟩
 simp only[map_add,map_mul,←h.sq]
 ring
theorem axis(i:Coord):Short φ G b (φ A*φ (MvPolynomial.X i)):=by
 by_cases hi:i=3
 · subst i
   have hB:Low b B:=⟨h.mid,s.mid⟩
   refine⟨_,1,hB.neg,Low.one,?_⟩
   rw[h.form,map_add,map_mul,map_neg,map_one]
   ring
 have hx:active (MvPolynomial.X i:Script) 2:=by
  intro j hj
  rw[mem_vars_iff_degreeOf_ne_zero,degreeOf_X] at hj
  split at hj<;>omega
 have hA:Low A.totalDegree A:=⟨h.coeff.weaken (by decide),le_rfl⟩
 have hi':Low 1 (MvPolynomial.X i:Script):=⟨hx,(totalDegree_X i).le⟩
 rw[←map_mul]
 exact plain _ _ ((hA.mul hi').mono s.coeff)
theorem expand_aux(hx:Short φ G (3*b*n) x)(hm:n≤m):
  Short φ G (3*b*m) (φ A^(m-n)*x):=by
 induction m,hm using Nat.le_induction with
 | base=>simpa
 | succ m hm ih=>
  have hA:Low b A:=⟨h.coeff.weaken (by decide),le_trans (Nat.le_succ _) s.coeff⟩
  rw[Nat.succ_sub hm,pow_succ',mul_assoc]
  convert mul h s (plain φ G hA) ih using 1<;>ring
theorem mon(ν:Coord →₀ ℕ)(e:E)(hn:((monomial ν e:Script)).totalDegree≤n):
  Short φ G (3*b*n) (φ A^n*φ (monomial ν e)):=by
 have he:∀P:Script,Short φ G (3*b*P.totalDegree) (φ A^P.totalDegree*φ P) →
   P.totalDegree≤n→ Short φ G (3*b*n) (φ A^n*φ P):=by
  intro P hx hp
  have hy:=expand_aux h s hx hp
  rwa[←mul_assoc,←pow_add,Nat.sub_add_cancel hp] at hy
 refine he _ ?_ hn
 refine MvPolynomial.induction_on_monomial
  (motive:=fun P:Script=>Short φ G (3*b*P.totalDegree) (φ A^P.totalDegree*φ P)) ?_ ?_ ν e
 · intro e
   rw[totalDegree_C,mul_zero,pow_zero,one_mul]
   exact plain _ _ (Low.const _)
 · intro P i ih
   by_cases hp:P=0
   · rw[hp,zero_mul,map_zero,mul_zero];exact zero
   rw[totalDegree_mul_of_isDomain hp (X_ne_zero _),totalDegree_X,pow_succ,map_mul,mul_mul_mul_comm]
   convert mul h s ih (axis h s i) using 1<;>ring
theorem expand(hp:P.totalDegree≤n):Short φ G (3*b*n) (φ A^n*φ P):=by
 rw[P.as_sum,map_sum,Finset.mul_sum]
 refine sum fun ν hν=>mon h s _ _ ?_
 exact(totalDegree_monomial_le _ _).trans ((le_totalDegree hν).trans hp)
theorem ribbon_pair(hp:∀i≤m,x*z^i∈sheet φ (fun _=>1) (fun _=>1) n n):
  Short φ G (6*b*n+2*b) ((φ A^n*x)*h.flip (φ A^n*x)*(z-h.flip z)^m):=by
 have hv (i) (hi:i≤m):Short φ G (3*b*n) (φ A^n*x*z^i):=by
  obtain⟨P,hp,_,he⟩:=hp i hi
  rw[mul_assoc (φ A^n) x,←he]
  exact expand h s (total_of_cap hp)
 rw[sub_pow,Finset.mul_sum]
 apply sum
 intro i hi
 have hu:=flip h (hv (m-i) (by omega))
 rw[map_mul,map_pow] at hu
 have hr:=((mul h s (hv i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) hu).sign
  (i+m)).cast (m.choose i)
 convert hr using 1<;>ring
end Short
namespace Frame
include h s
theorem pair_height[CharP Φ 2130706433]
  (hp:∀i≤2*m,x*z^i∈sheet φ (fun _=>1) (fun _=>1) n n)(hx:x≠0):
  ∃P Q:Script,Low (6*b*n+2*b) P∧Low (6*b*n+2*b) Q∧φ Q≠0 ∧
   φ P=φ Q*((z-h.flip z)^2)^m:=by
 let y:=φ A^n*x
 have hy:y≠0:=mul_ne_zero (pow_ne_zero n h.coeffnz) hx
 have hf:h.flip (y*h.flip y)=y*h.flip y:=by rw[map_mul,h.flip_flip,mul_comm]
 have ht:h.flip ((z-h.flip z)^2)=(z-h.flip z)^2:=by
  rw[map_pow,map_sub,h.flip_flip];ring
 have hp':=Short.ribbon_pair h s hp
 rw[pow_mul] at hp'
 obtain⟨P,hP,hp₀⟩:=Short.fixed h hp' (by
  change h.flip (y*h.flip y*_)=_
  rw[map_mul,hf,map_pow,ht])
 have ho:=Short.ribbon_pair h s (m:=0) (x:=x) (z:=z) (n:=n)
  (fun i hi=>hp i (by omega))
 rw[pow_zero,mul_one] at ho
 obtain⟨Q,hQ,hq₀⟩:=Short.fixed h ho hf
 refine⟨P,Q,hP,hQ,?_,by rw[hq₀];exact hp₀⟩
 rw[hq₀]
 exact mul_ne_zero hy ((map_ne_zero h.flip).mpr hy)
end Frame
end Flux18
end Aster71.Plane
end
end
section
/-! Fractional coordinates and a quadratic relation over the two-variable base. -/
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace Flux18
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
structure Fractional(φ:Script →ₐ[E] Φ) (G:Script) (z:Φ) (P Q W:Script):Prop where
 first:active P 2
 second:active Q 2
 last:active W 2
 qnz:φ Q≠0
 wnz:φ W≠0
 eval:z*φ W=φ P+φ Q*φ G
variable(h:Frame φ H G A B Δ)
namespace Frame
include h
theorem flip_ne[CharP Φ 2130706433](hgen:∀y,y∈IntermediateField.adjoin Z {z}):
  h.flip z≠z:=by
 intro he
 have hv:h.flip (φ G)=φ G:=by
  refine IntermediateField.adjoin_induction (F:=Z) (motive:=fun y _=>h.flip y=y)
   ?_ ?_ ?_ ?_ ?_ (hgen (φ G))
  · rintro _ rfl;exact he
  · intro a
    exact h.flip_low (floor_base a.property)
  · intro a b _ _ ha hb
    rw[map_add,ha,hb]
  · intro a _ ha
    rw[map_inv₀,ha]
  intro a b _ _ ha hb
  rw[map_mul,ha,hb]
 rw[h.flip_G] at hv
 have hn:(2:Φ)≠0:=by simpa using (CharP.cast_eq_zero_iff Φ 2130706433 2).not.mpr (by decide)
 exact mul_ne_zero hn h.nz (by linear_combination -hv)
theorem exists_fractional(hn:h.flip z≠z):∃P Q W,Fractional φ G z P Q W:=by
 have ht:Twins φ G z (h.flip z):=(h.lift z).choose_spec
 obtain⟨x,y,t,hx,hy,ht,htn,hz,hf⟩:=ht
 have hyn:y≠0:=by
  intro he
  apply hn
  apply mul_right_cancel₀ htn
  rw[hf,hz,he,zero_mul,add_zero,sub_zero]
 obtain⟨P,U,hP,hU,hu,hp⟩:=chart_floor hx
 obtain⟨Q,V,hQ,hV,hv,hq⟩:=chart_floor hy
 obtain⟨W,J,hW,hJ,hj,hw⟩:=chart_floor ht
 have a:=hU.weaken (by decide:(1:Coord)≤2)
 have b:=hV.weaken (by decide:(1:Coord)≤2)
 have c:=hJ.weaken (by decide:(1:Coord)≤2)
 refine⟨P*V*J,Q*U*J,W*U*V,mult_active (mult_active hP b) c,
  mult_active (mult_active hQ a) c,mult_active (mult_active hW a) b,?_,?_,?_⟩
 · rw[map_mul,map_mul,hq]
   exact mul_ne_zero (mul_ne_zero (mul_ne_zero hyn hv) hu) hj
 · rw[map_mul,map_mul,hw]
   exact mul_ne_zero (mul_ne_zero (mul_ne_zero htn hj) hu) hv
 simp only[map_mul,hp,hq,hw]
 linear_combination φ U*φ V*φ J*hz
theorem fixed_relation(ht:Transcendental Z z)(hn:h.flip z≠z)
  (hgen:∀y,y∈IntermediateField.adjoin Z {z}):
  ∃a b c:Φ,a∈Z∧b∈Z∧c∈Z∧(a≠0∨b≠0) ∧
   a*z*h.flip z+b*(z+h.flip z)=c:=by
 obtain⟨a,b,c,d,ha,hb,hc,hd,he,hdn⟩:=h.flip_mobius ht hgen
 have hs:=congrArg h.flip he
 rw[map_mul,map_add,map_mul,map_add,map_mul,h.flip_flip,h.flip_low (floor_base ha),
  h.flip_low (floor_base hb),h.flip_low (floor_base hc),h.flip_low (floor_base hd)] at hs
 have h₀:a+d=0:=(mul_eq_zero.mp (show(h.flip z-z)*(a+d)=0 by
  linear_combination he-hs)).resolve_left (sub_ne_zero.mpr hn)
 refine⟨c,d,b,hc,hd,hb,?_,?_⟩
 · by_contra! hcd
   exact hdn (by rw[hcd.1,hcd.2,zero_mul,add_zero])
 linear_combination he+z*h₀
theorem base_relation(ht:Transcendental Z z)(hn:h.flip z≠z)
  (hgen:∀y,y∈IntermediateField.adjoin Z {z}):
  ∃L M N:Script,active L 1∧active M 1∧active N 1∧(L≠0∨M≠0) ∧
   φ L*z*h.flip z+φ M*(z+h.flip z)=φ N:=by
 obtain⟨a,b,c,ha,hb,hc,hnz,he⟩:=h.fixed_relation ht hn hgen
 obtain⟨P,U,hP,hU,hu,hp⟩:=chart_base ha
 obtain⟨Q,V,hQ,hV,hv,hq⟩:=chart_base hb
 obtain⟨W,J,hW,hJ,hj,hw⟩:=chart_base hc
 refine⟨P*V*J,Q*U*J,W*U*V,mult_active (mult_active hP hV) hJ,
  mult_active (mult_active hQ hU) hJ,mult_active (mult_active hW hU) hV,?_,?_⟩
 · rcases hnz with ha|hb
   · left
     have h₀:φ (P*V*J)≠0:=by
      rw[map_mul,map_mul,hp]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hu) hv) hj
     exact fun h=>h₀ (by rw[h,map_zero])
   right
   have h₀:φ (Q*U*J)≠0:=by
    rw[map_mul,map_mul,hq]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hb hv) hu) hj
   exact fun h=>h₀ (by rw[h,map_zero])
 simp only[map_mul,hp,hq,hw]
 linear_combination φ U*φ V*φ J*he
end Frame
namespace Fractional
variable(r:Fractional φ G z P Q W)
include r
theorem notzero:Q≠0∧W≠0:=
 ⟨fun hz=>r.qnz (by rw[hz,map_zero]),fun hz=>r.wnz (by rw[hz,map_zero])⟩
include h
theorem conjugate:h.flip z*φ W=φ P-φ Q*φ G:=by
 have he:=congrArg h.flip r.eval
 rw[map_mul,h.flip_axis r.last,map_add,map_mul,h.flip_axis r.first,h.flip_axis r.second,
  h.flip_G,mul_neg,←sub_eq_add_neg] at he
 exact he
theorem square:(z-h.flip z)^2*φ (W^2)=φ ((2*Q)^2*Δ):=by
 have he:(z-h.flip z)*φ W=2*φ Q*φ G:=by linear_combination r.eval-r.conjugate h
 rw[map_pow,←mul_pow,he,mul_pow,map_mul,map_pow,map_mul,map_ofNat,h.sq]
theorem relation(ht:Transcendental Z z)(hn:h.flip z≠z)
  (hgen:∀y,y∈IntermediateField.adjoin Z {z}):
  ∃L M N:Script,active L 1∧active M 1∧active N 1∧(L≠0∨M≠0) ∧
   L*(P^2-Δ*Q^2)+2*M*P*W=N*W^2:=by
 obtain⟨L,M,N,hL,hM,hN,h₀,he⟩:=h.base_relation ht hn hgen
 refine⟨L,M,N,hL,hM,hN,h₀,low_injective h.ker h.sep ?_ ?_ ?_⟩
 · apply kept_iff.mp
   have ha:=kept_iff.mpr r.first
   have hb:=kept_iff.mpr r.second
   have hc:=kept_iff.mpr r.last
   have hd:=kept_iff.mpr h.disc
   have h₁:=kept_iff.mpr (hL.weaken (by decide:(1:Coord)≤2))
   have h₂:=kept_iff.mpr (hM.weaken (by decide:(1:Coord)≤2))
   have h₃:WeightCap (mask (2:Coord)) 0 (2:Script):=by
    simpa only[map_ofNat] using WeightCap.const (w:=mask (2:Coord)) (2:E)
   exact(h₁.mul ((ha.pow 2).sub (hd.mul (hb.pow 2)))).add (((h₃.mul h₂).mul ha).mul hc)
 · exact mult_active (hN.weaken (by decide)) (kept_iff.mp ((kept_iff.mpr r.last).pow 2))
 simp only[map_add,map_mul,map_sub,map_pow,map_ofNat,←h.sq]
 have hv:φ P^2-φ G^2*φ Q^2=z*φ W*(h.flip z*φ W):=by rw[r.eval,r.conjugate h];ring
 rw[hv]
 linear_combination φ W^2*he-φ M*φ W*r.eval-φ M*φ W*r.conjugate h
end Fractional
end Flux18
end Aster71.Plane
end
end
section
/-! Elementary orders of factors in the three free coordinates. -/
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace Flux18
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
def Exact(F:Script)(n:ℕ)(P:Script):= ∃U:Script,P=F^n*U∧ ¬ F∣U
theorem prime_deg(hF:Prime F):0<F.totalDegree:=by
 by_contra! h
 obtain he:=totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
 have hn:F.coeff 0≠0:=fun h=>hF.ne_zero (he.trans (by rw[h,map_zero]))
 exact hF.not_isUnit (he.symm ▸ (isUnit_iff_ne_zero.mpr hn).map MvPolynomial.C)
theorem prime_dvd_deg(hF:Prime F)(hp:P≠0)(hd:F^n∣P):n≤P.totalDegree:=by
 induction n generalizing P with
 | zero=>omega
 | succ n ih=>
  obtain⟨Q,hQ⟩:=hd
  rw[pow_succ',mul_assoc] at hQ
  rw[hQ] at hp ⊢
  have hn:=right_ne_zero_of_mul hp
  have ht:=ih hn (dvd_mul_right ..)
  rw[totalDegree_mul_of_isDomain hF.ne_zero hn]
  have:=prime_deg hF
  omega
theorem prime_C(hF:Prime F){c:E}(hc:c≠0):¬ F∣MvPolynomial.C c:=by
 intro he
 have hn:(MvPolynomial.C c:Script)≠0:=(map_ne_zero_iff _ (C_injective Coord E)).mpr hc
 have h:=prime_dvd_deg (n:=1) hF hn (by rwa[pow_one])
 rw[totalDegree_C] at h
 omega
theorem prime_two[CharP E 2130706433](hF:Prime F):¬ F∣(2:Script):=by
 have hn:(2:E)≠0:=by simpa using (CharP.cast_eq_zero_iff E 2130706433 2).not.mpr (by decide)
 simpa only[map_ofNat] using prime_C hF hn
namespace Exact
theorem get(hF:Prime F)(hp:P≠0):∃n,Exact F n P:=
 ⟨_,(FiniteMultiplicity.of_prime_left hF hp).exists_eq_pow_mul_and_not_dvd⟩
theorem lower(hp:Exact F n P):F^n∣P:=by
 obtain⟨U,hU,_⟩:=hp
 exact⟨U,hU⟩
theorem upper(hp:Exact F n P)(hF:Prime F)(hd:F^m∣P):m≤n:=by
 by_contra! hn
 obtain⟨U,hU,hu⟩:=hp
 have ht:=(pow_dvd_pow F (Nat.succ_le_of_lt hn)).trans hd
 rw[hU,pow_succ] at ht
 exact hu ((mul_dvd_mul_iff_left (pow_ne_zero n hF.ne_zero)).mp ht)
theorem zero(hp:¬ F∣P):Exact F 0 P:=⟨_,by rw[pow_zero,one_mul],hp⟩
theorem mul(hp:Exact F n P)(hq:Exact F m Q)(hF:Prime F):
  Exact F (n+m) (P*Q):=by
 obtain⟨U,rfl,hu⟩:=hp
 obtain⟨V,rfl,hv⟩:=hq
 exact⟨U*V,by rw[pow_add,mul_mul_mul_comm],fun h=>(hF.dvd_or_dvd h).elim hu hv⟩
theorem pow(hp:Exact F n P)(hF:Prime F)(m:ℕ):Exact F (n*m) (P^m):=by
 obtain⟨U,rfl,hu⟩:=hp
 exact⟨U^m,by rw[mul_pow,pow_mul],fun h=>hu (hF.dvd_of_dvd_pow h)⟩
theorem compare(hp:Exact F n P)(hq:Exact F m Q)(hF:Prime F)(hu:U≠0)
  (he:P*U=Q*V):m≤n+U.totalDegree:=by
 obtain⟨a,ha⟩:=get hF hu
 have hv:F^m∣P*U:=by rw[he];exact dvd_mul_of_dvd_left hq.lower _
 exact((hp.mul ha hF).upper hF hv).trans
  (Nat.add_le_add_left (prime_dvd_deg hF hu ha.lower) n)
end Exact
variable(h:Frame φ H G A B Δ)(s:Size A B Δ b)(r:Fractional φ G z P Q W)
theorem low_mul(hP:active P 2)(hQ:active Q 2):active (P*Q) 2:=mult_active hP hQ
theorem low_pow(hP:active P 2)(n:ℕ):active (P^n) 2:=
 kept_iff.mp ((kept_iff.mpr hP).pow n)
include h s r
theorem Fractional.price[CharP E 2130706433][CharP Φ 2130706433]
  (hn:h.flip z≠z)(hr:Ribbon φ (fun _=>1) z m t)(hm:0<m)
  (hF:Prime F)(hΔ:Exact F 1 Δ)(hq:Exact F i Q)(hw:Exact F j W):
  2*i+1≤2*j+12*b*t∧2*j≤2*i+1+12*b*t:=by
 obtain⟨c,hc⟩:=hr
 have hh (n:ℕ):
   (2*i+1)*n≤(2*j)*n+(6*b*(2*n*t+c)+2*b) ∧
   (2*j)*n≤(2*i+1)*n+(6*b*(2*n*t+c)+2*b):=by
  obtain⟨d,hd,hd'⟩:=hc (2*n)
  obtain⟨U,V,hU,hV,hv,hu⟩:=h.pair_height s (z:=z) (m:=n) (n:=2*n*t+c)
   (fun i hi=>hd' i (hi.trans (Nat.le_mul_of_pos_right _ hm))) hd
  have hv':V≠0:=fun e=>hv (by rw[e,map_zero])
  have hu':U≠0:=fun e=>mul_ne_zero hv
   (pow_ne_zero n (pow_ne_zero 2 (sub_ne_zero.mpr (Ne.symm hn)))) (hu.symm.trans (by rw[e,map_zero]))
  have hs:active (2:Script) 2:=kept_iff.mp (by
   simpa only[map_ofNat] using WeightCap.const (w:=mask (2:Coord)) (2:E))
  have he:(W^2)^n*U=((2*Q)^2*Δ)^n*V:=by
   apply low_injective h.ker h.sep
    (low_mul (low_pow (low_pow r.last _) _) hU.1)
    (low_mul (low_pow (low_mul (low_pow (low_mul hs r.second) _) h.disc) _) hV.1)
   rw[map_mul,map_mul,map_pow φ (W^2),map_pow φ ((2*Q)^2*Δ),hu,←r.square h,mul_pow]
   ring
  have he₁:=(hw.pow hF 2).pow hF n
  have he₂:=((((Exact.zero (prime_two hF)).mul hq hF).pow hF 2).mul hΔ hF).pow hF n
  rw[zero_add,mul_comm i 2] at he₂
  rw[mul_comm j 2] at he₁
  exact⟨(he₁.compare he₂ hF hu' he).trans (Nat.add_le_add_left hU.2 _),
   (he₂.compare he₁ hF hv' he.symm).trans (Nat.add_le_add_left hV.2 _)⟩
 constructor
 · refine natural_coeff (c:=6*b*c+2*b) fun n=> ?_
   convert (hh n).1 using 1<;>ring
 refine natural_coeff (c:=6*b*c+2*b) fun n=> ?_
 convert (hh n).2 using 1<;>ring
end Flux18
end Aster71.Plane
end
end
section
/-! The derivative of the trace cannot create a pole along a vertical divisor. -/
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B D₀₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace Flux18
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
local notation "dx" => (MvPolynomial.pderiv (2:Coord))
theorem keeps(hf:dx F=0)(hP:F^n∣P):F^n∣dx P:=by
 obtain⟨U,rfl⟩:=hP
 rw[pderiv_mul,Derivation.leibniz_pow,hf,smul_zero,smul_zero,zero_mul,zero_add]
 exact dvd_mul_right ..
def cross(P W:Script):Script:=dx P*W-P*dx W
theorem cross_drop[CharP E 2130706433](hF:Prime F)(hf:dx F=0)
  (hQ:F^i∣Q)(hW:F^j∣W)(hΔ:F∣Δ)(hn:W≠0)
  (hL:dx L=0)(hM:dx M=0)(hN:dx N=0)(hl:L≠0∨M≠0)
  (h:L*(P^2-Δ*Q^2)+2*M*P*W=N*W^2):
  F^(i+j)∣cross P W:=by
 let Y₀:=L*P+M*W
 let D₀:=(dx (Δ*Q^2))*W-2*(Δ*Q^2)*dx W
 have h₀:=congrArg dx h
 have htwo:dx (2:Script)=0:=by
  rw[show(2:Script)=1+1 by norm_num,map_add,Derivation.map_one_eq_zero,add_zero]
 simp only[map_add,map_sub,pderiv_mul,htwo,hL,hM,hN,zero_mul,mul_zero,zero_add,add_zero] at h₀
 have hP:dx (P^2)=2*P*dx P:=by rw[sq,pderiv_mul];ring
 have hW':dx (W^2)=2*W*dx W:=by rw[sq,pderiv_mul];ring
 rw[hP,hW'] at h₀
 have he:2*Y₀*cross P W=L*D₀:=by
  unfold Y₀ cross D₀
  rw[pderiv_mul]
  linear_combination W*h₀-2*dx W*h
 have hu:L*cross P W=dx Y₀*W-Y₀*dx W:=by
  unfold cross Y₀
  rw[map_add,pderiv_mul,pderiv_mul,hL,hM]
  ring
 by_cases hv:cross P W=0
 · rw[hv];exact dvd_zero _
 have hy:Y₀≠0:=by
  intro hY
  rw[hY,map_zero,zero_mul,zero_mul,sub_zero] at hu
  have hL':=(mul_eq_zero.mp hu).resolve_right hv
  unfold Y₀ at hY
  rw[hL',zero_mul,zero_add] at hY
  exact hl.elim (fun h=>h hL') (fun h=>mul_ne_zero h hn hY)
 obtain⟨r,hr⟩:=Exact.get hF hy
 obtain⟨t,ht⟩:=Exact.get hF hv
 have hQ':F^(1+i*2)∣Δ*Q^2:=by
  rw[pow_add,pow_one,pow_mul]
  exact mul_dvd_mul hΔ (pow_dvd_pow_of_dvd hQ 2)
 have hC:F^(1+i*2+j)∣D₀:=by
  rw[pow_add _ _ j]
  exact dvd_sub (mul_dvd_mul (keeps hf hQ') hW)
   (mul_dvd_mul (dvd_mul_of_dvd_right hQ' _) (keeps hf hW))
 have hd:F^(r+j)∣ L*cross P W:=by
  rw[hu,pow_add]
  exact dvd_sub (mul_dvd_mul (keeps hf hr.lower) hW)
   (mul_dvd_mul hr.lower (keeps hf hW))
 have hd':F^((1+i*2+j)+(r+j))∣2*Y₀*(cross P W)^2:=by
  rw[pow_add _ _ (r+j),show(2:Script)*Y₀*(cross P W)^2=D₀*(L*cross P W) by
   linear_combination cross P W*he]
  exact mul_dvd_mul hC hd
 have ht':=(((Exact.zero (prime_two hF)).mul hr hF).mul (ht.pow hF 2) hF).upper hF hd'
 exact(pow_dvd_pow F (show i+j≤t by clear * - ht'; omega)).trans ht.lower
end Flux18
end Aster71.Plane
end
end
section
/-! The odd component of the stationary equation. -/
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B D₀₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace Flux18
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
local notation "dx" => (MvPolynomial.pderiv (2:Coord))
theorem Frame.chain(h:Frame φ H G A B Δ)(hf:Flow φ d₀ δ)(hp:active P 2):
  φ A*δ (φ P)=φ (transportD d₀ A B P)+φ G*φ (dx P):=by
 rewrite [hf.short_chain hp,transportD_apply,map_sub,map_mul,map_mul,h.form,map_add,map_mul]
 ring
theorem Frame.rise(h:Frame φ H G A B Δ)(hf:Flow φ d₀ δ):
  2*φ Δ*(φ A*δ (φ G))=φ G*(φ (transportD d₀ A B Δ)+φ G*φ (dx Δ)):=by
 have hu:=congrArg δ h.sq
 rw[pow_two,δ.leibniz,smul_eq_mul] at hu
 rw[←h.chain hf h.disc]
 linear_combination φ G*φ A*hu-2*φ A*δ (φ G)*h.sq
theorem low_zero:active (0:Script) 2:=kept_iff.mp WeightCap.zero
theorem low_add(hP:active P 2)(hQ:active Q 2):active (P+Q) 2:=
 kept_iff.mp ((kept_iff.mpr hP).add (kept_iff.mpr hQ))
theorem low_sub(hP:active P 2)(hQ:active Q 2):active (P-Q) 2:=
 kept_iff.mp ((kept_iff.mpr hP).sub (kept_iff.mpr hQ))
theorem low_two:active (2:Script) 2:=
 kept_iff.mp (by simpa only[map_ofNat] using WeightCap.const (w:=mask (2:Coord)) (2:E))
theorem Frame.low_transport(h:Frame φ H G A B Δ)(d:Derivation ℤ E E)(hp:active P 2):
  active (transportD d A B P) 2:=
 low_sub (low_mul (h.coeff.weaken (by decide)) hp.shifted) (low_mul h.mid (active_pd hp))
private theorem odd_formula{a b d e f g l p q t u v x s:Φ}
  (h:s^2=d)(hv:2*d*v=s*(e+s*f))
  (he:t*(a+s*b+(g+s*l)*s+q*v)-(p+q*s)*(u+s*x)=0):
  (2*d*(b*t-p*x+(t*g-q*u))+t*q*e)*s+
   (2*d*(t*a-p*u+d*(t*l-q*x))+t*q*d*f)=0:=by
 linear_combination 2*d*he-t*q*hv-(2*d*(t*l-q*x)+t*q*f)*h
theorem Fractional.odd(h:Frame φ H G A B Δ)(r:Fractional φ G z P Q W)
  (hf:Flow φ d₀ δ)(hz:δ z=0):
  2*Δ*(cross P W+(W*transportD d₀ A B Q-Q*transportD d₀ A B W)) +
   W*Q*transportD d₀ A B Δ=0:=by
 let U₀:=transportD d₀ A B
 have h₀:φ W*(φ (U₀ P)+φ G*φ (dx P)+(φ (U₀ Q)+φ G*φ (dx Q))*φ G+
   φ Q*(φ A*δ (φ G)))-(φ P+φ Q*φ G)*(φ (U₀ W)+φ G*φ (dx W))=0:=by
  unfold U₀
  rw[←h.chain hf r.first,←h.chain hf r.second,←h.chain hf r.last,←r.eval]
  have hu:=congrArg δ r.eval
  rw[δ.leibniz,hz,smul_zero,add_zero,map_add,δ.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul] at hu
  linear_combination -φ W*φ A*hu
 have he:=odd_formula h.sq (h.rise hf) h₀
 let V₀:=2*Δ*(cross P W+(W*U₀ Q-Q*U₀ W))+W*Q*U₀ Δ
 let V₁:=2*Δ*(W*U₀ P-P*U₀ W+Δ*(W*dx Q-Q*dx W))+W*Q*Δ*dx Δ
 have hV₀:active V₀ 2:=low_add
  (low_mul (low_mul low_two h.disc) (low_add (low_sub (low_mul (active_pd r.first) r.last)
   (low_mul r.first (active_pd r.last))) (low_sub
    (low_mul r.last (h.low_transport d₀ r.second))
    (low_mul r.second (h.low_transport d₀ r.last)))))
  (low_mul (low_mul r.last r.second) (h.low_transport d₀ h.disc))
 have hV₁:active V₁ 2:=low_add
  (low_mul (low_mul low_two h.disc) (low_add (low_sub
   (low_mul r.last (h.low_transport d₀ r.first)) (low_mul r.first (h.low_transport d₀ r.last)))
   (low_mul h.disc (low_sub (low_mul r.last (active_pd r.second))
    (low_mul r.second (active_pd r.last))))))
  (low_mul (low_mul (low_mul r.last r.second) h.disc) (active_pd h.disc))
 have he₁:φ V₀*φ G+φ V₁=0:=by
  simp only[V₀,V₁,cross,map_mul,map_ofNat,map_add,map_sub]
  exact he
 have hg:=disjoint_pair h.ker h.top h.linear (floor_active φ hV₀) (floor_active φ hV₁) he₁
 exact low_injective h.ker h.sep hV₀ low_zero (by rw[hg.1,map_zero])
end Flux18
end Aster71.Plane
end
end
section
/-! Vertical prime divisors in the discriminant. -/
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane
open Deck Gauge Pool MvPolynomial Koala73.Geometry Koala73.Loom
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{H G A B C₀ Δ P Q U V W:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ:Derivation ℤ Φ Φ}
 {a b c i j m n t u:ℕ}{x y z w:Φ}
local notation "pd" => MvPolynomial.pderiv
local notation "TT" => (MvPolynomial.X 3 : MvPolynomial Coord E)
namespace Flux18
variable{F J K L M N:MvPolynomial Coord E}
local notation "Script" => MvPolynomial Coord E
local notation "Z" => base φ 2
theorem principal_part(D:Derivation ℤ (Script) (Script))(F U:Script)(i:ℕ):
  F*D (F^i*U)=F^i*((i:Script)*U*D F+F*D U):=by
 cases i with
 | zero=>simp
 | succ i=>
  rw[D.leibniz,smul_eq_mul,smul_eq_mul,D.leibniz_pow,nsmul_eq_mul,smul_eq_mul,
   Nat.succ_sub_one,pow_succ]
  ring
theorem prime_cast[CharP E 2130706433](hF:Prime F)(hi:i≠j)
  (h₁:i<j+2130706433)(h₂:j< i+2130706433):¬ F∣(i:Script)-j:=by
 have he:(i:E)-(j:E)≠0:=by
  rcases lt_or_gt_of_ne hi with hm|hm
  · have hp:((j-i:ℕ):E)≠0:=(CharP.cast_eq_zero_iff E 2130706433 _).not.mpr
     (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    rw[Nat.cast_sub hm.le] at hp
    exact sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hp))
  rw[←Nat.cast_sub hm.le]
  exact(CharP.cast_eq_zero_iff E 2130706433 _).not.mpr
   (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
 simpa only[map_sub,map_natCast] using prime_C hF he
theorem odd_dvd[CharP E 2130706433](D:Derivation ℤ (Script) (Script))
  (hF:Prime F)(hΔ:Exact F 1 Δ)(hq:Exact F i Q)(hw:Exact F j W)
  (hJ:F^(i+j)∣J)(hp:2*i+1<2*j+2130706433)(hp':2*j<2*i+1+2130706433)
  (he:2*Δ*(J+(W*D Q-Q*D W))+W*Q*D Δ=0):F∣D Δ:=by
 obtain⟨T,hT,ht⟩:=hΔ
 rw[pow_one] at hT
 obtain⟨U,hU,hu⟩:=hq
 obtain⟨V,hV,hv⟩:=hw
 obtain⟨J₀,hJ₀⟩:=hJ
 subst Q W Δ J
 have ha:2*T*(F*(F^(i+j)*J₀)+((F^j*V)*(F*D (F^i*U))-
   (F^i*U)*(F*D (F^j*V))))+(F^j*V)*(F^i*U)*(F*D T+T*D F)=0:=by
  rw[D.leibniz F T,smul_eq_mul,smul_eq_mul] at he
  linear_combination he
 rw[principal_part D F U i,principal_part D F V j] at ha
 have hb:V*U*T*((↑(2*i+1):Script)-↑(2*j))*D F =
   F*(-(2*T*(J₀+(V*D U-U*D V))+V*U*D T)):=by
  apply mul_left_cancel₀ (pow_ne_zero (i+j) hF.ne_zero)
  simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,pow_add] at ha ⊢
  linear_combination ha
 have hc:F∣D F:=(hF.dvd_or_dvd (show F∣V*U*T*((↑(2*i+1):Script)-↑(2*j))*D F
  from ⟨_,hb⟩)).resolve_left (by
   rw[hF.dvd_mul,hF.dvd_mul,hF.dvd_mul]
   exact not_or_intro (not_or_intro (not_or_intro hv hu) ht)
    (prime_cast hF (by clear * -; omega) hp hp'))
 rw[D.leibniz,smul_eq_mul,smul_eq_mul]
 exact dvd_add (dvd_mul_right ..) (dvd_mul_of_dvd_right hc _)
theorem no_vertical[CharP E 2130706433][CharP Φ 2130706433]
  (h:Frame φ H G A B Δ)(s:Size A B Δ b)
  (hf:Flow φ d₀ δ)(hz:δ z=0)(ht:Transcendental Z z)
  (hs:axis φ 2∈IntermediateField.adjoin Z {z})
  (hr:Ribbon φ (fun _=>1) z m t)(hm:0<m)(hp:12*b*t<2130706433)
  (hF:Prime F)(hfv:pd 2 F=0)(hΔ:Exact F 1 Δ):
  F∣transportD d₀ A B Δ:=by
 have hgen:=hf.generated h.frac hz hs
 have hn:=h.flip_ne hgen
 obtain⟨P,Q,W,r⟩:=h.exists_fractional hn
 obtain⟨i,hi⟩:=Exact.get hF r.notzero.1
 obtain⟨j,hj⟩:=Exact.get hF r.notzero.2
 obtain⟨hh,h₀⟩:=r.price h s hn hr hm hF hΔ hi hj
 obtain⟨L,M,N,hL,hM,hN,hl,he⟩:=r.relation h ht hn hgen
 have ht₀:=hΔ.lower
 rw[pow_one] at ht₀
 have hx:=cross_drop hF hfv hi.lower hj.lower ht₀ r.notzero.2
  (hL.silent (by decide:(1:Coord)<2)) (hM.silent (by decide:(1:Coord)<2))
  (hN.silent (by decide:(1:Coord)<2)) hl he
 exact odd_dvd _ hF hΔ hi hj hx (by clear * - hp hh; omega) (by omega) (r.odd h hf hz)
end Flux18
end Aster71.Plane
end
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 19000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable{E F:Type} [Field E][Field F]
  {n m i j:ℕ}
variable{k H:Type} [Field k][Field H][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][Algebra (Polynomial F) H]
 [IsFractionRing (Polynomial F) H]{d:Derivation ℤ E E}{δ:Derivation ℤ H H}{v:F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable{P Q:Polynomial F}{δ₀:Derivation ℤ F F}
local notation "Coord" => Fin 4
variable{N g:ℕ}{φ:MvPolynomial Coord E →+* F}{ψ:MvPolynomial Coord E →+* H}
 {M:Motion E Coord}{f:Family}{b:f.Basis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:Rate}{W:Coord→ℕ}{l:ℕ}
variable{D:Ideal (MvPolynomial Coord E)}{G:Graph E}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 {i₀:Coord} [Infinite E]
open MvPolynomial
variable{b₀ w₀:ℕ}
open Coast
section
structure SleekSeven(P:Ideal (MvPolynomial Coord E)) (S:Finset K)
  (basis:f.Basis)(ι:K →+* E)(u:E)(d:Derivation ℤ E E)
  (j:K→ Coord→E)(n:ℕ)(r:Rate)(B:Box Coord)(l s v:ℕ)
  (Q:MvPolynomial Coord E):Prop where
 heavy:Heavy B P S j s v l ((r.c+1:ℚ)/l) r.surface
 jets:JetData f ι u d j S 3 n
 law:Q∈P
 sep:pderiv 3 Q∉P
 regular:∀z∈S,(scalarMotion d Q).Regular d (j z)
 speed₂:(scalarMotion d Q).Small B.T 9
 tangent:Tangent ((scalarMotion d Q).differential d) P
 singular:(scalarMotion d Q).check d basis ι u n r.x∈P
variable{P₀:Ideal (MvPolynomial Coord E)}{j:K→ Coord→E}{basis:f.Basis}{v₂:ℕ}{B₁:Box Coord}
 {U:MvPolynomial Coord E}
theorem SleekSeven.reconstruct(h:SleekSeven P₀ T basis ι u d j n r B₁ l s v₂ U)
  (hr:r.Valid basis.d)(hn:2*r.x≤n)(hl:l≤r.c)(ht:l≤r.surface):
  ∃(F:Type) (_:Field F) (φ:MvPolynomial Coord E →+* F),P₀=RingHom.ker φ ∧
   Nonempty (Reconstruction φ basis ι u (scalarMotion d U) d n r.x):=by
 obtain⟨F,inst,φ,rfl,hh⟩:=fraction_point P₀ h.heavy.prime
 have hD:φ (scalarMotion d U).D≠0:=by
  have h₀:φ (pderiv 3 U)≠0:=h.sep
  simpa only[scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
 obtain⟨δ,hδ⟩:=Orbit.exists_orbit hh h.tangent hD (by rw[scalar_rate,map_mul])
 have hl':=h.heavy.scale
 have h₁:1≤(r.c+1:ℚ)/l:=by
  rw[le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast (show l≤r.c+1 by omega)
 have h₂:1≤(r.surface:ℚ)/l:=by rw[le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
 have hm:=h.heavy.moving (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
 obtain⟨hd,hx,_⟩:=hr.bounds
 obtain⟨y,hy,hy',q,hq,hq'⟩:=hδ.pair (b:=basis) h.jets.constant h.jets.unit
  h.jets.char h.jets.fresh hm (by omega:basis.d<r.x) hn (RingHom.mem_ker.mp h.singular)
 exact⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩
end
section
variable{F₀ G₀:MvPolynomial Coord E}
open Plane
theorem swift_formula(d:Derivation ℤ E E)(F G P:MvPolynomial Coord E):
  (swift d F G).differential d P=F*dr d 1 (after 3) P+G*pderiv 3 P:=by
 simp only[swift,Motion.differential,dr_apply,one_mul,mul_add,mul_sum]
 have he (i:Coord):(if i=3 then G else F*after 3 i)*pderiv i P =
   F*(after 3 i*pderiv i P)+if i=3 then G*pderiv 3 P else 0:=by
  by_cases h:i=3
  · subst i;simp[after]
  simp[h,mul_assoc]
 simp only[he,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
 ring
theorem Plane.Quick.normal(h:Quick d R F₀ G₀ s v₀):Normal d (swift d F₀ G₀):=by
 rw[Normal,swift_formula]
 change _+G₀*pderiv 3 F₀=_
 rw[h.lower.silent Dp,mul_zero,add_zero]
 rfl
theorem Plane.Quick.invariant(h:Quick d R F₀ G₀ s v₀):
  Tangent ((swift d F₀ G₀).differential d) (Ideal.span {R}):=by
 apply Tangent.principal
 rw[swift_formula,Ideal.mem_span_singleton]
 simpa only[add_comm,mul_comm] using h.contact
theorem Plane.Quick.parallel(h:Quick d R F₀ G₀ s v₀):
  Parallel d (Ideal.span {R}) (swift d F₀ G₀) (scalarMotion d R):=by
 intro P
 have he:(scalarMotion d R).differential d P =
   pderiv 3 R*Implicit.delta d (after 3) R 3 P:=by
  simp only[scalarMotion,Implicit.motion,Implicit.delta,Motion.differential,dr_apply,mul_sum,mul_add,mul_assoc]
 rw[he,Implicit.delta_formula,swift_formula,Ideal.mem_span_singleton]
 apply dvd_trans h.contact
 refine⟨pderiv 3 R*pderiv 3 P,?_⟩
 change pderiv 3 R*pderiv 3 R*_-F₀*_=_
 ring
theorem Plane.Quick.samples(h:Quick d R F₀ G₀ s v₀){x:Coord→E}
  (ha:Aligned d x 3)(he:eval x R=0)(hn:eval x (pderiv 3 R)≠0)
  (hu:eval x (pderiv 3 (pderiv 3 R))≠0):(swift d F₀ G₀).Regular d x:=by
 have hv:eval x G₀=eval x F₀*d (x 3):=by
  have hh:=(ha.full_regular he hn).velocity 3
  change eval x (pderiv 3 R*Implicit.W d (after 3) R 3 3) =
   eval x (pderiv 3 R*pderiv 3 R)*d (x 3) at hh
  rw[eval_mul,eval_mul,mul_assoc] at hh
  replace hh:=mul_left_cancel₀ hn hh
  rw[Implicit.W,if_pos rfl,show(after 3 3:MvPolynomial Coord E)=0 by simp[after],
   mul_zero,zero_sub,map_neg] at hh
  have hc:=h.contact
  obtain⟨P,hP⟩:=hc
  have hy:=congrArg (eval x) hP
  rw[eval_add,eval_mul,eval_mul,eval_mul,he,zero_mul] at hy
  apply mul_left_cancel₀ hn
  linear_combination hy+eval x F₀*hh
 have hw (i:Coord):eval x ((swift d F₀ G₀).v i)=eval x (swift d F₀ G₀).D*d (x i):=by
  simp only[swift]
  split
  · subst i;exact hv
  rename_i hi
  have hh:=ha.trimmed i hi
  rw[freeze_full] at hh
  rw[eval_mul,hh]
 refine⟨h.regular _ he hn hu,?_,hw⟩
 have hy:(swift d F₀ G₀).differential d (swift d F₀ G₀).D =
   (swift d F₀ G₀).D*(swift d F₀ G₀).R:=h.normal
 have hy':=congrArg (eval x) hy
 rw[Motion.differential,dr_eval d _ _ x hw,eval_mul] at hy'
 exact mul_left_cancel₀ (h.regular _ he hn hu) hy'.symm
theorem quick_scale_price(c r l q v:ℕ)(L C₀:ℚ)
  (hc:95000≤c)(hr:49584≤r)(hl:0<l)
  (hs:l=3*q)(hv:0<v)(hp:0<L)(he:L*((q*v:ℕ):ℚ)^2≤C₀):
  180000000*v*L≤((c+1:ℚ)/l)*(r/l)*C₀:=by
 apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity:
   0≤((c+1:ℚ)/l)*(r/l)))
 rw[div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
 rw[hs]
 push_cast
 have hc':(95000:ℚ)≤c:=by exact_mod_cast hc
 have hr':(49584:ℚ)≤r:=by exact_mod_cast hr
 have hv':(1:ℚ)≤v:=by exact_mod_cast (show 1≤v from hv)
 have hh:(1620000000:ℚ)≤(c+1:ℚ)*r*v:=
  calc
   _≤(95000:ℚ)*49584*1:=by norm_num
   _≤_:=mul_le_mul (mul_le_mul (by linarith only[hc']) hr'
     (by norm_num) (by positivity)) hv' (by norm_num) (by positivity)
 calc
  _=1620000000*(L*q^2*v):=by ring
  _≤((c+1:ℚ)*r*v)*(L*q^2*v):=mul_le_mul_of_nonneg_right hh (by positivity)
  _=_:=by ring
theorem SleekSeven.quickClosed(h:SleekSeven D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:2≤v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:ChartBound k D ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.bounds.2.2.2.1
 have ht:=hr.bounds.2.2.2.2.2.1
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.reconstruct hr (by omega) (by clear * - hl h3 hc; omega) (by omega)
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,Sees φ (scalarMotion d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact point_le fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
  hr.bounds.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
 have hu:Cap (coeffRank k g.A g.B) 2 (204000*9*L):=by
  refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) Dp h.law hR hcut h.heavy.dim_eq
   (e:=2*L) (by change L<2*L;linarith only [hp]) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t:=by
  apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.law
  have hi':=(h.regular z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm:=hg.mass h.heavy.prime h.heavy.dim_eq Dp he hu
  (b:=180000000*v₀*L) (by
   norm_num[Nat.factorial]
   have hx:(2:ℚ)*L≤v₀*L:=mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hp.le
   linarith only [hp,hx])
 apply h.heavy.excess
 refine cap_mono hm (fun _=>le_rfl) ?_
 have hl':=h.heavy.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by clear * - hl hl' hq; omega
 apply quick_scale_price _ _ _ q _ _ _ hc ht hl' hq (by omega) hp
 apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by clear * - hl hl' hq; omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
theorem Sleek.quickClosed(h:Sleek D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
  (hι:ι=(lifted E).comp κ₀)(hd:NaturalDeriv k d)
  (hchar:∀i:ℕ,i+1<2130706433→(i+1:E)≠0)
  (hr:r.Valid b.d)(hn:2*r.x+1000000≤n)(hn':n≤2130706433)
  (hv:2≤v₀)(hl:l≤49584)(h3:3∣l)(hi:B₀.T=Fin.val)
  (ha:∀i,l*v₀*B₀.S i≤B₀.a)(hb:l*v₀≤B₀.b)
  (hR:ShortEq k R)
  (hcut:ChartBound k D ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) 1):
  False:=by
 have hc:=hr.bounds.2.2.2.1
 have ht:=hr.bounds.2.2.2.2.2.1
 obtain⟨F,inst,φ,rfl,⟨g⟩⟩:=h.reconstruct hr (by omega) (by omega) (by omega)
 letI:=((baseMap φ).comp (lifted E:k →+* E)).toAlgebra
 have hbase:∀c:k,baseMap φ (lifted E c)=algebraMap k F c:=fun _=>rfl
 have hs:∀z∈T,Sees φ (scalarMotion d R) g.deriv (j₀ z):=by
  intro z _ A _ _ he
  exact point_le fun i=>he i (g.orbit.lower i)
 have hg:=g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
  hr.bounds.2.2.1 (by omega)
 let L:=(MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
 have hp:0<L:=MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
 have hu:Cap (coeffRank k g.A g.B) 2 (204000*7*L):=by
  refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
   (fun i hi'=>by rw[hi];omega) Dp h.law hR hcut h.heavy.dim_eq
   (e:=2*L) (by change L<2*L;linarith only [hp]) ?_
  push_cast
  apply le_of_eq
  ring
 have he (z:K) (hz:z∈T):∃t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t:=by
  apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.law
  have hi':=(h.regular z hz).unit
  change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R*MvPolynomial.pderiv 3 R)≠0 at hi'
  rw[map_mul] at hi'
  exact left_ne_zero_of_mul hi'
 have hm:=hg.mass h.heavy.prime h.heavy.dim_eq Dp he hu
  (b:=180000000*v₀*L) (by
   norm_num[Nat.factorial]
   have hx:(2:ℚ)*L≤v₀*L:=mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hp.le
   linarith only [hp,hx])
 apply h.heavy.excess
 refine cap_mono hm (fun _=>le_rfl) ?_
 have hl':=h.heavy.scale
 obtain⟨q,hq⟩:=h3
 have hq':0<q:=by omega
 apply quick_scale_price _ _ _ q _ _ _ hc ht hl' hq (by omega) hp
 apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
 · exact fun i=>(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega:q≤l))).trans (ha i)
 · intro i
   rw[hi,mul_comm (q*v₀)]
   refine(Nat.mul_le_mul_right _ (show i.val≤3 by omega)).trans ?_
   rwa[←mul_assoc,←hq]
variable{steps extra price:ℕ}
/-- Price the tangent degree at this row's actual weight. -/
structure RapidReserve(r:Rate) (d b s price extra steps:ℕ):Prop where
 upper:(r.c+1)*(r.surface+extra)≤price^2
 room:r.wt d+steps≤(r.x-18826)*(r.surface+extra)
 size:steps<2130706433
 positive:0<steps
 tangent:b*(r.wt d*s)≤ steps*43200
theorem RapidReserve.money(h:RapidReserve r b.d b₀ s price extra steps):
  ((r.c+1:ℚ)/l)*((↑(r.surface+extra:ℕ):ℚ)/l)≤(price:ℚ)^2/(l:ℚ)^2:=by
 rw[div_mul_div_comm,pow_two (l:ℚ)]
 apply div_le_div_of_nonneg_right _ (by positivity)
 exact_mod_cast h.upper
theorem reserveWide(hr:r.Valid b.d)(hb:b₀≤17)(hs:s≤3*b₀-5)
  (hw:7724500000*(43200+b₀*s)≤price^2*43200):
  ∃extra steps,RapidReserve r b.d b₀ s price extra steps ∧
   65000≤r.surface+extra:=by
 let t:=b₀*s
 let a:=r.surface*t/43200+1
 let e:=max a (65000-r.surface)
 let x:=r.x-18826
 have hx:0<x:=by have:=hr.bounds;unfold x;omega
 have hstep:r.surface*t≤a*43200:=by unfold a;clear * -; omega
 have hcut:a*43200≤r.surface*t+43200:=by unfold a;clear * - hstep; omega
 have hc:=hr.bounds.2.2.2.2.1
 have hlim:=hr.charges.2.2.1
 have hsize:t≤782:=(Nat.mul_le_mul hb (by clear * - hb hs hx; omega:s≤46)).trans Dp
 have ha:a≤1364:=by
  have:=Nat.mul_le_mul hr.ceiling hsize
  unfold a
  clear * - hstep this; omega
 have hu:(r.c+1)*(r.surface+a)*43200≤7724500000*(43200+t):=by
  have h₀:=Nat.mul_le_mul_left (r.c+1) hcut
  have h₁:=Nat.mul_le_mul_right (43200+t) hlim.le
  nlinarith only[h₀,h₁,hc]
 have hru:=hr.charges.1.le
 rw[Nat.mul_comm r.surface] at hru
 refine⟨e,x*a,⟨?_,?_,?_,mul_pos hx (Nat.succ_pos _),?_⟩,by unfold e;clear * - ha; omega⟩
 · apply Nat.le_of_mul_le_mul_right _ (by decide:0<43200)
   by_cases hh:65000≤r.surface+a
   · rw[show e=a by unfold e;clear * - hstep hh; omega]
     exact hu.trans hw
   rw[show r.surface+e=65000 by unfold e;clear * - hstep ha hh; omega]
   calc
    _≤117717*65000*43200:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
    _≤7724500000*43200:=by decide
    _≤7724500000*(43200+b₀*s):=Nat.mul_le_mul_left _ (Nat.le_add_right ..)
    _≤price^2*43200:=hw
 · change r.wt b.d+x*a≤x*(r.surface+e)
   rw[Nat.mul_add x r.surface e]
   have hxa:x*a≤x*e:=Nat.mul_le_mul_left x (by unfold e;exact le_max_left ..)
   exact Nat.add_le_add hru hxa
 · have hmx:x≤37236:=(Nat.sub_le ..).trans hr.bounds.2.2.1
   exact lt_of_le_of_lt (Nat.mul_le_mul hmx ha) Dp
 calc
  _≤b₀*(x*r.surface*s):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hru)
  _=x*(r.surface*t):=by unfold t;ring
  _≤x*(a*43200):=Nat.mul_le_mul_left _ hstep
  _=x*a*43200:=by ring
theorem Heavy.rapidFresh[CharP E 2130706433]
  (spec:RapidReserve r b.d b₀ s price extra steps)
  (hh':Quick d R F₀ G₀ s v₀)(hmax':b₀≤17)
  (h:Heavy B₀ D T j₀ s v₀ l ((r.c+1:ℚ)/l) (r.surface+extra))
  (hr:r.Valid b.d)(hn:2*r.x≤n)
  (hJ:JetData f ι u d j₀ T 3 n)
  (hm:∀z∈T,(swift d F₀ G₀).Regular d (j₀ z))
  (hcost:65000≤r.surface+extra)
  (hs:Speeds B₀ l s v₀)(h₁:(swift d F₀ G₀).Small B₀.S s)
  (h₂:(swift d F₀ G₀).Small B₀.T v₀)
  (hv:2≤v₀)(hs':v₀≤ s)(hmax:s≤54)
  (hR:R∈D)(hq:Prime R)(hdeg:R.totalDegree≤b₀)(hbnd:b₀≤28)
  (hsep:pderiv 3 R∉D)
  (hf:(swift d F₀ G₀).check d b ι u n r.x∉Ideal.span {R}):
  Tangent ((swift d F₀ G₀).differential d) D∧(swift d F₀ G₀).check d b ι u n r.x∈D:=by
 let M₀:=swift d F₀ G₀
 let Q:=M₀.check d b ι u n r.x
 obtain⟨hb,hx,_,_,_,ht,_⟩:=hr.bounds
 have h':b.d≤r.x:=by omega
 have hfee:Tariff B₀ s v₀ Q (r.wt b.d):=
  ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
 have hw:18826<r.x:=by omega
 have he:=spec.room
 generalize hδ:(18826:ℕ)=δ₁ at hw he
 have hc:=Motion.controlled h₁ h₂ hm
 have hQ:Still (M₀.differential d) D steps Q:=h.still hfee
  (t:=r.x-δ₁) (by clear * - hδ hw; omega) he (hJ.check hm rfl b hδ hw.le hn)
  (fun z hz=>Tangent.thickened (hm z hz).velocity _) hc.deriv
 refine⟨?_,hQ 0 spec.positive⟩
 have hzero:Tangent (M₀.differential d) (Ideal.span {R}):=
  hh'.invariant
 have hT:=hzero.inside ((Ideal.span_singleton_le_iff_mem _).mpr hR)
  (Ideal.mem_span_singleton_self R)
 by_cases hl:affineDegree D≤43200
 · refine Tangent.low h.prime h.dim_eq hq hR hsep (hT 100)
    (p:=2130706433) Dp (by omega) ?_
   intro F hF hF'
   have hh:F.totalDegree≤43200:=by exact_mod_cast hF'.trans hl
   have ht':Tariff B₀ s v₀ F 64800:=by
    constructor
    · rw[hs.first]
      exact(WeightCap.of_total hh).mono (by clear * - hv hs' hmax; omega)
    rw[hs.second]
    exact(weight_ordinary (k:=3) (fun i=>by omega) _).mono (by clear * - hv hh; omega)
   exact h.still ht' (t:=1) Dp (by omega)
    (fun z hz=>thick_one.mpr (h.sites z hz _ hF)) hc.samples hc.deriv
 apply Tangent.test h.prime h.dim_eq hq hf (hT steps) hQ (p:=2130706433) spec.size
 have hd:Q.totalDegree≤r.wt b.d*s:=by
  have ht':=hfee.first
  rw[hs.first] at ht'
  exact total_of_cap ht'
 have hq':(R.totalDegree:ℚ)*Q.totalDegree≤ steps*43200:=by
  exact_mod_cast (Nat.mul_le_mul hdeg hd).trans spec.tangent
 change (R.totalDegree:ℚ)*Q.totalDegree<_
 exact lt_of_le_of_lt hq' (mul_lt_mul_of_pos_left (lt_of_not_ge hl) (by exact_mod_cast spec.positive))
theorem JetData.rapid_surface7[CharP E 2130706433]
  (h:JetData f ι (ν Polynomial.X) d j₀ T 3 n)(hb:PhysicalBase k d ι n)
  (hr:r.Valid b.d)(ht:90000000000000000≤T.card)
  (hq:Prime R)(hR:ShortEq k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hs:Speeds B₀ 6 s v₀)
  (hdeg:Law R 3 b₀ 7)(hq':Quick d R F₀ G₀ s v₀)(hmax:b₀≤17)
  (hu':∀z∈T,eval (j₀ z) (pderiv 3 (pderiv 3 R))≠0)
  (hv₀:2≤v₀)(hs':v₀≤ s)(hmax':s≤3*b₀-5)
  (hw:7724500000*(43200+b₀*s)≤price^2*43200):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (((price:ℕ):ℚ)^2/(6:ℚ)^2):=by
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have hW:(scalarMotion d R).Small Fin.val 9:=hdeg.second Dp
 have hf:=h.ambientFresh hb hr ⟨by omega,Or.inr ht⟩ hq (hdeg.ordinary.trans (by omega:b₀≤28))
  hR hv ha hW Dp (Or.inl Dp)
 have h₁:(swift d F₀ G₀).Small B₀.S s:=by
  rw[hs.first];exact hq'.first
 have h₂:(swift d F₀ G₀).Small B₀.T v₀:=by
  rw[hs.second];exact hq'.second
 have hn:=hb.length
 have hc:=hr.bounds.2.2.2.1
 have hx:=hr.bounds.2.2.1
 have ht':=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hquick:=fun z hz=>hq'.samples (h.aligned z hz) (hv z hz) (ha z hz) (hu' z hz)
 have hc':=(swift d F₀ G₀).onCurve hquick h.init h.constant h.unit h.char h.fresh
  h.inside h.inj hs.pos h₁ h₂ hs.horizontal hs.vertical
 have hcurve:RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 1 ((r.c:ℚ)/6):=by
  refine hc'.all hr (by clear * - hn ht'; omega) (by omega) ?_
  simpa only[Motion.flow,swift,eval_X] using h.values
 obtain⟨extra,steps,spec,hcost⟩:=reserveWide (b₀:=b₀) hr hmax hmax' hw
 refine RateCap.mono ?_ (spec.money (l:=6))
 intro D hD hp hd
 rw[←load_incident]
 let U:=incident D T j₀
 have hu:U⊆T:=incident_sub
 have hsites (z:K) (hz:z∈U):j₀ z∈zeroLocus E D:=(mem_incident.mp hz).2
 have hreg (z:K) (hz:z∈U):(scalarMotion d R).Regular d (j₀ z):=
  (h.aligned z (hu hz)).full_regular (hv z (hu hz)) (ha z (hu hz))
 by_contra hh
 have hH:Heavy B₀ D U j₀ s v₀ 6 ((r.c+1:ℚ)/6) (r.surface+extra):=
  ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
   ((hcurve.restrict hD).sub hu).mono (by push_cast;linarith),hh⟩
 have hD':=hD (Ideal.mem_span_singleton_self R)
 have hsep:pderiv 3 R∉D:=by
  intro h'
  have he:U.card=0:=card_eq_zero.mpr (eq_empty_of_forall_notMem
   (fun z hz=>ha z (hu hz) (by rw[←aeval_eq_eval];exact hsites z hz _ h')))
  exact hh (load_unit hd (by rw[he,Nat.cast_zero];positivity))
 have hsep':F₀∉D:=by
  intro h'
  have he:U.card=0:=card_eq_zero.mpr (eq_empty_of_forall_notMem
   (fun z hz=>(hquick z (hu hz)).unit (by rw[←aeval_eq_eval];exact hsites z hz _ h')))
  exact hh (load_unit hd (by rw[he,Nat.cast_zero];positivity))
 have hb':b.d≤r.x:=by have:=hr.bounds;omega
 have hcomp (P:Ideal (MvPolynomial Coord E)) (hp:P.IsPrime) (hhP:Ideal.span {R}≤P) (hu:pderiv 3 R∉P) (hf₀:F₀∉P)
   (htan:Tangent ((swift d F₀ G₀).differential d) P):
   (swift d F₀ G₀).check d b ι (ν Polynomial.X) n r.x∈P↔
   (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x∈P:=
  hq'.parallel.check hp hhP hf₀ (hp.mul_notMem hu hu) htan
   hq'.normal (scalar_rate d R) rfl h.char b ι _ hb' (by clear * - hn hx; omega)
 have hzero:=hq'.invariant
 have haux:=mt (hcomp _ (Ideal.isPrime_span_singleton_of_prime hq) le_rfl
  (fun hx=>hsep (hD hx)) (fun hx=>hsep' (hD hx)) hzero).mp hf
 have hr':=fun z hz=>hquick z (hu hz)
 obtain⟨htan,hsing⟩:=hH.rapidFresh spec hq' hmax hr (by omega) (h.sub hu (le_refl 3))
  hr' hcost hs h₁ h₂ hv₀ hs' (by clear * - hmax hmax'; omega) hD' hq hdeg.ordinary (by omega) hsep haux
 have hI:SleekSeven D U b ι (ν Polynomial.X) d j₀ n r B₀ 6 s v₀ R:=
  ⟨hH.weakerFresh,h.sub hu (le_refl 3),hD',hsep,hreg,
   by rw[hs.second];exact hW,hq'.parallel.tangent hp hD hsep' htan,
   (hcomp _ hp hD hsep hsep' htan).mp hsing⟩
 exact hI.quickClosed hι hb.deriv hb.char hr (by clear * - hn hx; omega) hb.upper hv₀ Dp
  Dp hs.second
  (fun i=>by rw[hs.first,mul_one];exact(Nat.mul_le_mul_left _ hs').trans hs.horizontal)
  hs.vertical hR (chart_two hD' hR hq hf hI.singular (Or.inr rfl))
theorem JetData.rapid_surface[CharP E 2130706433]
  (h:JetData f ι (ν Polynomial.X) d j₀ T 3 n)(hb:PhysicalBase k d ι n)
  (hr:r.Valid b.d)(ht:60000000000000000≤T.card)
  (hq:Prime R)(hR:ShortEq k R)
  (hv:∀z∈T,eval (j₀ z) R=0)
  (ha:∀z∈T,eval (j₀ z) (pderiv 3 R)≠0)
  (hs:Speeds B₀ 6 s v₀)
  (hdeg:Law R 3 b₀ 6)(hq':Quick d R F₀ G₀ s v₀)(hmax:b₀≤17)
  (hu':∀z∈T,eval (j₀ z) (pderiv 3 (pderiv 3 R))≠0)
  (hv₀:2≤v₀)(hs':v₀≤ s)(hmax':s≤3*b₀-5)
  (hw:7724500000*(43200+b₀*s)≤price^2*43200):
  RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 2 (((price:ℕ):ℚ)^2/(6:ℚ)^2):=by
 obtain⟨κ₀,hι⟩:=hb.inclusion
 have hW:(scalarMotion d R).Small Fin.val 7:=hdeg.second Dp
 have hf:=h.ambientFresh hb hr ⟨ht,Or.inl Dp⟩ hq (hdeg.ordinary.trans (by omega:b₀≤28))
  hR hv ha hW Dp (Or.inl Dp)
 have h₁:(swift d F₀ G₀).Small B₀.S s:=by
  rw[hs.first];exact hq'.first
 have h₂:(swift d F₀ G₀).Small B₀.T v₀:=by
  rw[hs.second];exact hq'.second
 have hn:=hb.length
 have hc:=hr.bounds.2.2.2.1
 have hx:=hr.bounds.2.2.1
 have ht':=hr.bounds.2.2.2.2.2.2.2.2.2.1
 have hquick:=fun z hz=>hq'.samples (h.aligned z hz) (hv z hz) (ha z hz) (hu' z hz)
 have hc':=(swift d F₀ G₀).onCurve hquick h.init h.constant h.unit h.char h.fresh
  h.inside h.inj hs.pos h₁ h₂ hs.horizontal hs.vertical
 have hcurve:RateCap (B₀.chart E) (Ideal.span {R}) T j₀ (fun _=>1) 1 ((r.c:ℚ)/6):=by
  refine hc'.all hr (by omega) (by omega) ?_
  simpa only[Motion.flow,swift,eval_X] using h.values
 obtain⟨extra,steps,spec,hcost⟩:=reserveWide (b₀:=b₀) hr hmax hmax' hw
 refine RateCap.mono ?_ (spec.money (l:=6))
 intro D hD hp hd
 rw[←load_incident]
 let U:=incident D T j₀
 have hu:U⊆T:=incident_sub
 have hsites (z:K) (hz:z∈U):j₀ z∈zeroLocus E D:=(mem_incident.mp hz).2
 have hreg (z:K) (hz:z∈U):(scalarMotion d R).Regular d (j₀ z):=
  (h.aligned z (hu hz)).full_regular (hv z (hu hz)) (ha z (hu hz))
 by_contra hh
 have hH:Heavy B₀ D U j₀ s v₀ 6 ((r.c+1:ℚ)/6) (r.surface+extra):=
  ⟨hp,hd,hsites,hs.pos,hs.horizontal,hs.vertical,by positivity,
   ((hcurve.restrict hD).sub hu).mono (by push_cast;linarith),hh⟩
 have hD':=hD (Ideal.mem_span_singleton_self R)
 have hsep:pderiv 3 R∉D:=by
  intro h'
  have he:U.card=0:=card_eq_zero.mpr (eq_empty_of_forall_notMem
   (fun z hz=>ha z (hu hz) (by rw[←aeval_eq_eval];exact hsites z hz _ h')))
  exact hh (load_unit hd (by rw[he,Nat.cast_zero];positivity))
 have hsep':F₀∉D:=by
  intro h'
  have he:U.card=0:=card_eq_zero.mpr (eq_empty_of_forall_notMem
   (fun z hz=>(hquick z (hu hz)).unit (by rw[←aeval_eq_eval];exact hsites z hz _ h')))
  exact hh (load_unit hd (by rw[he,Nat.cast_zero];positivity))
 have hb':b.d≤r.x:=by have:=hr.bounds;omega
 have hcomp (P:Ideal (MvPolynomial Coord E)) (hp:P.IsPrime) (hhP:Ideal.span {R}≤P) (hu:pderiv 3 R∉P) (hf₀:F₀∉P)
   (htan:Tangent ((swift d F₀ G₀).differential d) P):
   (swift d F₀ G₀).check d b ι (ν Polynomial.X) n r.x∈P↔
   (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x∈P:=
  hq'.parallel.check hp hhP hf₀ (hp.mul_notMem hu hu) htan
   hq'.normal (scalar_rate d R) rfl h.char b ι _ hb' (by omega)
 have hzero:=hq'.invariant
 have haux:=mt (hcomp _ (Ideal.isPrime_span_singleton_of_prime hq) le_rfl
  (fun hx=>hsep (hD hx)) (fun hx=>hsep' (hD hx)) hzero).mp hf
 have hr':=fun z hz=>hquick z (hu hz)
 obtain⟨htan,hsing⟩:=hH.rapidFresh spec hq' hmax hr (by omega) (h.sub hu (le_refl 3))
  hr' hcost hs h₁ h₂ hv₀ hs' (by omega) hD' hq hdeg.ordinary (by omega) hsep haux
 have hI:Sleek D U b ι (ν Polynomial.X) d j₀ n r B₀ 6 s v₀ R:=
  ⟨hH.weakerFresh,h.sub hu (le_refl 3),hD',hsep,hreg,
   by rw[hs.second];exact hW,hq'.parallel.tangent hp hD hsep' htan,
   (hcomp _ hp hD hsep hsep' htan).mp hsing⟩
 exact hI.quickClosed hι hb.deriv hb.char hr (by omega) hb.upper hv₀ Dp
  Dp hs.second
  (fun i=>by rw[hs.first,mul_one];exact(Nat.mul_le_mul_left _ hs').trans hs.horizontal)
  hs.vertical hR (chart_two hD' hR hq hf hI.singular (Or.inr rfl))
end
end Aster71
end
end
section
noncomputable section
namespace Aster71.Swell.Affine
open Deck Tests
abbrev Scheme:=(ℕ×ℕ×Bool)×Bool
variable{σ:Scheme}{b u₁:ℕ}
def stride(σ:Scheme):=if σ.2 then 1 else if 30≤σ.1.1 then 1 else 2
def amount(σ:Scheme)(b u:ℕ):=if σ.1.1<20 then Tests.income b u else 264939999999999998
def budget(σ:Scheme)(b u:ℕ):=
 if 30≤σ.1.1 then (if σ.1.1=31 then Tests.income b u else 264939999999999998)
 else amount σ b u-170000000000000
def verticalFast(r:ℕ)(m:Bool):=if r=4∧m=true then 4 else if r=2∧m=false then 2 else 3
def horizontalFast(χ r:ℕ)(m:Bool)(b:ℕ):=if r=4∧m=true then max 4 (3*b-5) else max 3 (if r=2∧χ=24∧b=13 then (if m=true then 20 else 33) else if r=2∧(χ=14∨χ=15∨χ=24)∧b=12 then (if m=true then 18 else 30) else if r=2∧m=true then 2*b-5 else if r=3∧12≤b then 3*b-10 else if r=3∧9≤b then 3*b-9 else 3*b-5)
def height(σ:Scheme)(u:ℕ):=if σ.2 then verticalFast σ.1.2.1 σ.1.2.2 else vertical u
def lengthX(σ:Scheme)(b u:ℕ):=if σ.2 then horizontalFast σ.1.1 σ.1.2.1 σ.1.2.2 b else horizontal b u
def fastWage(n:ℕ):=87890+(41*n+39)/40
theorem fastWage_bound(n:ℕ)(_hn:n≤782):
  7724500000*(43200+n)≤fastWage n^2*43200:=by
 have hh:41*n≤40*((41*n+39)/40):=by omega
 unfold fastWage
 nlinarith only[hh,Nat.zero_le n,sq_nonneg ((41*n+39)/40)]
theorem fastWage_pos(n:ℕ):0<fastWage n:=by
 unfold fastWage
 omega
def wage(σ:Scheme)(b u:ℕ):=if σ.2 then fastWage (b*lengthX σ b u) else rate b u
def cost(σ:Scheme)(b u a w:ℕ):ℚ:=
 let s:=lengthX σ b u
 let t:=height σ u
 (wage σ b u:ℚ)^2*Census.mixed s t b u a w
def gross(σ:Scheme)(b u a w:ℕ):ℕ:=
 let s:=lengthX σ b u
 let t:=height σ u
 wage σ b u^2*t*((6*u*a+6*w*b)*t+12*u*w*s-11*u*w*t)
def bill(σ:Scheme)(b u a w:ℕ):ℕ:=(gross σ b u a w+35999999)/36000000
def billRate(σ:Scheme)(b u:ℕ):=bill σ b u (b-1) (u-2)
theorem gross_identity(ht:height σ u₁≤lengthX σ b u₁)(a w:ℕ):
  (gross σ b u₁ a w:ℚ)=36*cost σ b u₁ a w:=by
 have he:11*u₁*w*height σ u₁ ≤
   (6*u₁*a+6*w*b)*height σ u₁+12*u₁*w*lengthX σ b u₁:=by
  refine(Nat.mul_le_mul_left _ ht).trans (le_add_left ?_)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
 unfold gross cost
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 unfold Census.mixed
 push_cast
 ring
theorem price_le(hp:core b u₁)(a w:ℕ):
  cost σ b u₁ a w≤1000000*(bill σ b u₁ a w:ℚ):=by
 have ht:height σ u₁≤lengthX σ b u₁:=by
  unfold height lengthX
  split
  · unfold verticalFast horizontalFast;split_ifs<;>omega
  exact(bounds hp).2.2.2.2.2.1.le
 have he:=gross_identity ht a w
 have hh:(gross σ b u₁ a w:ℚ)≤36000000*(bill σ b u₁ a w:ℚ):=by
  exact_mod_cast (show gross σ b u₁ a w≤36000000*bill σ b u₁ a w by unfold bill;omega)
 linarith only[he,hh]
def both(σ:Scheme)(b u a w l:ℕ):=2*l*bill σ b u a w
def drift(σ:Scheme)(b u l:ℕ):=l*billRate σ b u
end Aster71.Swell.Affine
end
section TiltOffer
section
/-! The two rational limits used at each pole node allow linear interpolation. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Affine
variable{σ:Scheme}
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable{θ x y z x' y' z' R R':ℚ}
def fuel(σ:Scheme)(b u:ℕ):=budget σ b u/1000000-(Tests.fee b u b u+719999999)/720000000-18
def cutTestSpec19(c m n t x y z r:ℕ):=
 decide (923*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))
section
local infixl:65 (priority:=high) "+" => Nat.add
local infixl:65 (priority:=high) "-" => Nat.sub
local infixl:70 (priority:=high) "*" => Nat.mul
def cutTest(c m n t x y z r:ℕ):=
 Nat.blt (923*(m+n*x)*(y*z)+t*(x*r)) (c*(x*r)*(y*z))
end
private theorem cutTest_eq19 : cutTest = cutTestSpec19 := by
 funext c m n t x y z r
 apply Bool.eq_iff_iff.mpr
 simp only [cutTest,cutTestSpec19,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,decide_eq_true_eq]
 rfl
theorem cut_sound(hi:0< i)(hj:0<j)(hk:0<k)(hr:0<r)
  (h:cutTest c m n t i j k r=true):Cut c m n t i j k ((r:ℚ)/923):=by
 simp only[cutTest_eq19,cutTestSpec19,decide_eq_true_eq] at h
 have he:923*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k):=by exact_mod_cast h
 have h₁:(0:ℚ)< i:=by exact_mod_cast hi
 have h₂:(0:ℚ)<j:=by exact_mod_cast hj
 have h₃:(0:ℚ)<k:=by exact_mod_cast hk
 have h₄:(0:ℚ)<r:=by exact_mod_cast hr
 unfold Cut
 field_simp
 linarith only[he]
structure Offer(σ:Scheme) (b u a w l e:ℕ) (k y:ℚ):Prop where
 step:0≤k
 above:923*k<y
 cap:y≤923*l
 gain:Cut (fuel σ b u) (923*(both σ b u a w l+drift σ b u l)) (drift σ b u l)
  (923*both σ b u a w l*47215) y (y-923*k) y (y/923)
 bend:Cut (fuel σ b u) (923*(both σ b u a w l+drift σ b u l)) (drift σ b u l)
  (923*both σ b u a w l*hazard u) y (y-923*k) e (y/923)
theorem Offer.interpolate(h:0≤θ)(h':θ≤1)(he:0<e)
  (h₀:Offer σ b u a w l e x y)(h₁:Offer σ b u a w l e x' y'):
  Offer σ b u a w l e (blend θ x x') (blend θ y y'):=by
 have hx:=h₀.step
 have hx':=h₁.step
 have hy:=h₀.above
 have hy':=h₁.above
 have hp:0<y:=by linarith only[hx,hy]
 have hp':0<y':=by linarith only[hx',hy']
 have ht:0<x+1:=by linarith only[hx]
 have ht':0<x'+1:=by linarith only[hx']
 have hz:(0:ℚ)<e:=by exact_mod_cast he
 have hY:blend θ (y/923) (y'/923)=blend θ y y'/923:=by unfold blend;ring
 have hD:blend θ (y-923*x) (y'-923*x')=blend θ y y'-923*blend θ x x':=by unfold blend;ring
 constructor
 · exact(blend.self θ 0).symm.le.trans (blend.mono h h' hx hx')
 · have hd:=blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
   rw[hD] at hd
   exact sub_pos.mp hd
 · exact(blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
 · have hr:=Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy') hp hp' (by positivity) (by positivity) h₀.gain h₁.gain
   rwa[hY,hD] at hr
 · have hr:=Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
   rwa[hY,hD,blend.self] at hr
end Aster71.Swell.Affine
end
end
/- AsterCoastSlope71 -/
section
/-! Choose a slant with the required derivative and multiplicity costs. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Affine
variable{σ:Scheme}
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable{μ τ κ y:ℚ}
def nodeTestSpec19(σ:Scheme)(b u a w l e k y:ℕ):=
 let m:=both σ b u a w l
 let n:=drift σ b u l
 decide (923*k<y∧y≤923*l) &&
  cutTest (fuel σ b u) (923*(m+n)) n (923*m*47215) y (y-923*k) y y &&
  cutTest (fuel σ b u) (923*(m+n)) n (923*m*hazard u) y (y-923*k) e y
section
local infixl:65 (priority:=high) "+" => Nat.add
local infixl:65 (priority:=high) "-" => Nat.sub
local infixl:70 (priority:=high) "*" => Nat.mul
def nodeTest(σ:Scheme)(b u a w l e k y:ℕ):=
 let m:=both σ b u a w l
 let n:=drift σ b u l
 (Nat.blt (923*k) (y) && Nat.ble (y) (923*l)) &&
  cutTest (fuel σ b u) (923*(m+n)) n (923*m*47215) y (y-923*k) y y &&
  cutTest (fuel σ b u) (923*(m+n)) n (923*m*hazard u) y (y-923*k) e y
end
private theorem nodeTest_eq19 : nodeTest = nodeTestSpec19 := by
 funext σ b u a w l e k y
 apply Bool.eq_iff_iff.mpr
 simp only [nodeTest,nodeTestSpec19,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,decide_eq_true_eq]
 rfl
theorem node_sound(he:0<e)(h:nodeTest σ b u a w l e k j=true):
  Offer σ b u a w l e k j:=by
 simp only[nodeTest_eq19,nodeTestSpec19,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨ha,hb⟩,h₀⟩,h₁⟩:=h
 have hp:=Nat.sub_pos_of_lt ha
 have hx:=cut_sound ((Nat.zero_le _).trans_lt ha) hp ((Nat.zero_le _).trans_lt ha) ((Nat.zero_le _).trans_lt ha) h₀
 have hy:=cut_sound ((Nat.zero_le _).trans_lt ha) hp he ((Nat.zero_le _).trans_lt ha) h₁
 rw[Nat.cast_sub ha.le,Nat.cast_mul,Nat.cast_ofNat] at hx hy
 exact⟨Nat.cast_nonneg _,by exact_mod_cast ha,by exact_mod_cast hb,hx,hy⟩
def Slash(c m n k:ℕ)(μ τ:ℚ):=
 ((m:ℚ)+n)/(τ*τ)+n/τ+m/(μ*τ*(τ-k))<c
theorem slash(hp:0<y)(he:0<e)
  (hc:Cut c (923*(m+n)) n (923*m*47215) y (y-923*k) y (y/923))
  (hd:Cut c (923*(m+n)) n (923*m*t) y (y-923*k) e (y/923)):
  Slash c m n k (923/max 47215 ((t:ℚ)*y/e)) (y/923):=by
 unfold Cut at hc hd
 have hpay:(((923*(m+n):ℕ):ℚ))/(y*(y/923))=((m:ℚ)+n)/((y/923)*(y/923)):=by
  push_cast
  ring
 rw[hpay] at hc hd
 unfold Slash
 have he':(0:ℚ)<e:=by exact_mod_cast he
 have hR:y/923-k=(y-923*k)/923:=by ring
 rw[hR,max_def]
 split
 · rename_i h
   have hq:0<(t:ℚ)*y/e:=lt_of_lt_of_le (by norm_num) h
   have hq':(t:ℚ)≠0:=by
    intro h'
    rw[h',zero_mul,zero_div] at hq
    exact hq.false
   refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
   by_cases hz:y-923*k=0
   · simp[hz]
   · push_cast
     field_simp
 · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
   by_cases hz:y-923*k=0
   · simp[hz]
   · push_cast
     field_simp
theorem Offer.slope(he:0<e)(h:Offer σ b u a w l e k y):
  ∃κ μ τ:ℚ,47215≤κ∧0<μ∧k<τ∧τ≤l∧923=κ*μ ∧
   κ*(μ*τ)=y∧hazard u*(μ*τ)≤e ∧
   Slash (fuel σ b u) (both σ b u a w l) (drift σ b u l) k μ τ:=by
 have h₀:=h.above
 have h₁:=h.cap
 have hy:0<y:=lt_of_le_of_lt (by positivity) h₀
 let κ:ℚ:=max 47215 ((hazard u:ℚ)*y/e)
 have hk:47215≤κ:=le_max_left ..
 have hk':0<κ:=lt_of_lt_of_le (by norm_num) hk
 refine⟨κ,923/κ,y/923,hk,by positivity,by linarith only[h₀],by linarith only[h₁],
  ?_,?_,?_,slash hy he h.gain h.bend⟩
 · field_simp
 · field_simp
 · have he':(0:ℚ)<e:=by exact_mod_cast he
   have hz:(hazard u:ℚ)*y≤κ*e:=(div_le_iff₀ he').mp (le_max_right ..)
   field_simp
   linarith only[hz]
end Aster71.Swell.Affine
end
end
/- AsterCoastToll71 -/
section
/-! A passing node leaves insufficient room for the regular sample count. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Affine
variable{σ:Scheme}
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
open Tests
variable{μ τ:ℚ}
theorem Slash.toll(hp:core b u)(hl:l<18000000)(hμ:0<μ)(hk:k<τ)
  (hh:Slash (fuel σ b u) (both σ b u a w l) (drift σ b u l) k μ τ):
  Deck.shared l k μ τ (cost σ b u a w) (cost σ b u (b-1) (u-2)) ≤
   1000000*((fuel σ b u:ℚ)+18):=by
 let x:ℚ:= ⌈τ⌉₊
 let D:=μ*τ*(τ-k)
 have hτ:=(Nat.cast_nonneg _).trans_lt hk
 have hx:0≤x:=by unfold x;positivity
 have hD:0<D:=mul_pos (mul_pos hμ ((Nat.cast_nonneg _).trans_lt hk)) (sub_pos.mpr hk)
 have h₀:2*(l:ℚ)*cost σ b u a w≤1000000*(both σ b u a w l:ℚ):=by
  unfold both
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (price_le (σ:=σ) hp a w)
   (show(0:ℚ)≤2*l by positivity)]
 have h₁:x*l*cost σ b u (b-1) (u-2)≤1000000*x*(drift σ b u l:ℚ):=by
  unfold drift billRate
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (price_le (σ:=σ) hp (b-1) (u-2))
   (show(0:ℚ)≤x*l by positivity)]
 have h₂:(l:ℚ)≤18000000:=by exact_mod_cast hl.le
 have hx':x≤τ+1:=(Nat.ceil_lt_add_one hτ.le).le
 have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
  (by norm_num:(0:ℚ)≤1000000)) (Nat.cast_nonneg (drift σ b u l))
 have h₃:=add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
  (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
 refine h₃.trans ?_
 have he:(1000000*(both σ b u a w l:ℚ)+1000000*(τ+1)*(drift σ b u l:ℚ))/(τ*τ) =
   1000000*(((both σ b u a w l:ℚ)+drift σ b u l)/(τ*τ)+(drift σ b u l:ℚ)/τ):=by
  field_simp
 <;>ring
 rw[he,mul_div_assoc]
 change ((both σ b u a w l:ℚ)+drift σ b u l)/(τ*τ)+(drift σ b u l:ℚ)/τ+(both σ b u a w l:ℚ)/D<_ at hh
 linarith only[hh]
def Suitable(σ:Scheme)(b u a w l e q t r:ℕ):= ∃(k:ℕ)(y:ℚ),
 q*t<6*stride σ*(k+1)∧y<r+1∧Offer σ b u a w l e k y
end Aster71.Swell.Affine
end
end
noncomputable section
namespace Aster71.Swell.Affine
variable{σ:Scheme}
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable{x y:ℕ}{xs:List Node}
theorem Offer.segment(he:0<e)(hi:i<j)(hx:x≤y)(hk:k≤j)
  (h₀:Offer σ b u a w l e i x)(h₁:Offer σ b u a w l e j y):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
   Offer σ b u a w l e s z:=by
 by_cases h:k≤ i
 · refine⟨i,x,h,?_,h₀⟩
   rw[Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
   linarith
 have hp:0<j-i:=Nat.sub_pos_of_lt hi
 let θ:ℚ:=(k-i:ℕ)/(j-i:ℕ)
 have hD:(0:ℚ)<(j-i:ℕ):=by exact_mod_cast hp
 have ht:0≤θ:=by unfold θ;positivity
 have ht':θ≤1:=by
  rw[show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
  exact_mod_cast (Nat.sub_le_sub_right hk i)
 have hI:blend θ i j=k:=by
  have hd:(0:ℚ)<(j:ℚ)-i:=sub_pos.mpr (by exact_mod_cast hi)
  unfold blend θ
  rw[Nat.cast_sub (by omega:i≤k),Nat.cast_sub hi.le]
  field_simp
  ring
 have hY:blend θ x y=(x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ):=by
  unfold blend θ
  rw[Nat.cast_mul,Nat.cast_sub hx]
  ring
 refine⟨k,blend θ x y,le_rfl,?_,hI ▸ Offer.interpolate ht ht' he h₀ h₁⟩
 rw[hY,Nat.cast_add,add_assoc]
 exact add_lt_add_right (rounded _ _ hp) _
end Aster71.Swell.Affine
end
end TiltOffer
section TiltTurn
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.Affine
variable{σ:Scheme}
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable{θ x y z x' y' z' R R':ℚ}
-- Split the discrete collision charge into two convex terms.
def Turn(c m n t:ℕ)(x y z r:ℚ):=
 ((m:ℚ)+n)/(r*r)+n/r+(20*923*t/((38*y+78*923*x)*z)+(923/2:ℚ)*t/(y*z))<c
theorem Turn.interpolate(h:0≤θ)(h':θ≤1)
  (hx:0<x)(hx':0<x')(hy:0<y)(hy':0<y')(hz:0<z)(hz':0<z')
  (hR:0<R)(hR':0<R')
  (h₀:Turn c m n t x y z R)(h₁:Turn c m n t x' y' z' R'):
  Turn c m n t (blend θ x x') (blend θ y y') (blend θ z z') (blend θ R R'):=by
 have hT:blend θ (38*y+78*923*x) (38*y'+78*923*x') =
   38*blend θ y y'+78*923*blend θ x x':=by unfold blend;ring
 have hm:=fraction h h' hR hR' hR hR' (show 0≤(m:ℚ)+n by positivity)
 have hn:=fraction h h' hR hR' zero_lt_one zero_lt_one (Nat.cast_nonneg n)
 rw[blend.self,mul_one,mul_one,mul_one] at hn
 have ht:=fraction h h' (show 0<38*y+78*923*x by positivity)
  (show 0<38*y'+78*923*x' by positivity) hz hz' (show(0:ℚ)≤20*923*t by positivity)
 have hu:=fraction h h' hy hy' hz hz' (show(0:ℚ)≤(923/2:ℚ)*t by positivity)
 have hs:=add_le_add (add_le_add hm hn) (add_le_add ht hu)
 rw[hT,blend.add,blend.add,blend.add] at hs
 exact hs.trans_lt (blend.lt h h' h₀ h₁)
theorem turn_sound(hi:0< i)(he:0<e)(hj:923*i<j)
  (h:cutTest c (923*(m+n)) n (39*923*t*j) j (j-923*i) ((38*j+40*923*i)*e) j=true):
  Turn c m n t i (j-923*i) e (j/923):=by
 have hs:=cut_sound ((Nat.zero_le _).trans_lt hj) (Nat.sub_pos_of_lt hj)
  (show 0<(38*j+40*923*i)*e by positivity) ((Nat.zero_le _).trans_lt hj) h
 have ha:(0:ℚ)< i:=by exact_mod_cast hi
 have hb:(0:ℚ)<e:=by exact_mod_cast he
 have hc:(923:ℚ)*i<j:=by exact_mod_cast hj
 have hd:=sub_pos.mpr hc
 unfold Cut at hs
 rw[Nat.cast_sub hj.le] at hs
 push_cast at hs
 unfold Turn
 rw[show((923:ℚ)*(m+n))/(j*(j/923))=((m:ℚ)+n)/((j/923)*(j/923)) by ring] at hs
 refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hs
 rw[show(38:ℚ)*(j-923*i)+78*923*i=38*j+40*923*i by ring]
 field_simp
<;>ring
structure OfferF(σ:Scheme) (b u a w l e:ℕ) (k y:ℚ):Prop where
 step:0<k
 above:923*k<y
 cap:y≤923*l
 gain:Cut (fuel σ b u) (923*(both σ b u a w l+drift σ b u l)) (drift σ b u l)
  (39*923*both σ b u a w l*47215) y (y-923*k) (38*y+40*923*k) (y/923)
 bend:Turn (fuel σ b u) (both σ b u a w l) (drift σ b u l)
  (both σ b u a w l*hazard u) k (y-923*k) e (y/923)
theorem OfferF.interpolate(h:0≤θ)(h':θ≤1)(he:0<e)
  (h₀:OfferF σ b u a w l e x y)(h₁:OfferF σ b u a w l e x' y'):
  OfferF σ b u a w l e (blend θ x x') (blend θ y y'):=by
 have hx:=h₀.step
 have hx':=h₁.step
 have hy:=h₀.above
 have hy':=h₁.above
 have hp:0<y:=by linarith only[hx,hy]
 have hp':0<y':=by linarith only[hx',hy']
 have ht:0<x+1:=by linarith only[hx]
 have ht':0<x'+1:=by linarith only[hx']
 have hz:(0:ℚ)<e:=by exact_mod_cast he
 have hY:blend θ (y/923) (y'/923)=blend θ y y'/923:=by unfold blend;ring
 have hD:blend θ (y-923*x) (y'-923*x')=blend θ y y'-923*blend θ x x':=by unfold blend;ring
 constructor
 · exact blend.pos h h' hx hx'
 · have hd:=blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
   rw[hD] at hd
   exact sub_pos.mp hd
 · exact(blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
 · have hZ:blend θ (38*y+40*923*x) (38*y'+40*923*x')=
     38*blend θ y y'+40*923*blend θ x x':=by unfold blend;ring
   have hr:=Cut.interpolate h h' hp hp' (sub_pos.mpr hy) (sub_pos.mpr hy')
    (show 0<38*y+40*923*x by positivity) (show 0<38*y'+40*923*x' by positivity) (by positivity) (by positivity) h₀.gain h₁.gain
   rwa[hZ,hY,hD] at hr
 · have hr:=Turn.interpolate h h' hx hx' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
   rwa[hY,hD,blend.self] at hr
def nodeTestFSpec19(σ:Scheme)(b u a w l e k y:ℕ):=
 let m:=both σ b u a w l
 let n:=drift σ b u l
 decide (0<k∧923*k<y∧y≤923*l) &&
  cutTest (fuel σ b u) (923*(m+n)) n (39*923*m*47215) y (y-923*k) (38*y+40*923*k) y &&
  cutTest (fuel σ b u) (923*(m+n)) n (39*923*(m*hazard u)*y) y (y-923*k) ((38*y+40*923*k)*e) y
section
local infixl:65 (priority:=high) "+" => Nat.add
local infixl:65 (priority:=high) "-" => Nat.sub
local infixl:70 (priority:=high) "*" => Nat.mul
def nodeTestF(σ:Scheme)(b u a w l e k y:ℕ):=
 let m:=both σ b u a w l
 let n:=drift σ b u l
 (Nat.blt (0) (k) && (Nat.blt (923*k) (y) && Nat.ble (y) (923*l))) &&
  cutTest (fuel σ b u) (923*(m+n)) n (39*923*m*47215) y (y-923*k) (38*y+40*923*k) y &&
  cutTest (fuel σ b u) (923*(m+n)) n (39*923*(m*hazard u)*y) y (y-923*k) ((38*y+40*923*k)*e) y
end
private theorem nodeTestF_eq19 : nodeTestF = nodeTestFSpec19 := by
 funext σ b u a w l e k y
 apply Bool.eq_iff_iff.mpr
 simp only [nodeTestF,nodeTestFSpec19,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,decide_eq_true_eq]
 rfl
theorem node_soundF(he:0<e)(h:nodeTestF σ b u a w l e k j=true):
  OfferF σ b u a w l e k j:=by
 simp only[nodeTestF_eq19,nodeTestFSpec19,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩:=h
 have hx:=cut_sound ((Nat.zero_le _).trans_lt ha) (Nat.sub_pos_of_lt ha)
  (show 0<38*j+40*923*k by positivity) ((Nat.zero_le _).trans_lt ha) h₀
 rw[Nat.cast_sub ha.le] at hx
 simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at hx
 exact⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,turn_sound hk he ha h₁⟩
def SlashF(c m n k:ℕ)(μ τ:ℚ):=
 ((m:ℚ)+n)/(τ*τ)+n/τ+m/(μ*Gauge.shiftWidth μ τ k*(τ-k))<c
theorem slashF (hk : (0:ℚ)<k) (hp : 923*k<y) (he : 0<e)
    (hc : Cut c (923*(m+n)) n (39*923*m*47215) y (y-923*k) (38*y+40*923*k) (y/923))
    (hd : Turn c m n (m*t) (k:ℚ) (y-923*k) e (y/923)) :
    SlashF c m n k (923/max 47215 ((t:ℚ)*y/e)) (y/923) := by
  unfold Cut at hc
  have hpay : (((923*(m+n):ℕ):ℚ))/(y*(y/923))=((m:ℚ)+n)/((y/923)*(y/923)) := by
    push_cast
    ring
  rw [hpay] at hc
  unfold Turn at hd
  unfold SlashF
  have hh : 0<y := by linarith only [hk,hp]
  have hf := sub_pos.mpr hp
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/923-k=(y-923*k)/923 := by ring
  have hsmall : (923:ℚ)/max 47215 ((t:ℚ)*y/e) ≤ 1/46 := by
    have hm : (47215:ℚ) ≤ max 47215 ((t:ℚ)*y/e) := le_max_left ..
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hm)]
    linarith only [hm]
  rw [show (38:ℚ)*(y-923*k)+78*923*k=38*y+40*923*k by ring] at hd
  rw [Gauge.shiftWidth,ite_eq_left hsmall,Gauge.discreteWidth,hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    push_cast
    field_simp
    <;> ring
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    push_cast
    field_simp
    <;> ring
theorem OfferF.slope(he:0<e)(h:OfferF σ b u a w l e k y):
  ∃κ μ τ:ℚ,47215≤κ∧0<μ∧k<τ∧τ≤l∧923=κ*μ ∧
   κ*(μ*τ)=y∧hazard u*(μ*τ)≤e ∧
   SlashF (fuel σ b u) (both σ b u a w l) (drift σ b u l) k μ τ:=by
 have h₀:=h.above
 have h₁:=h.cap
 have hy:0<y:=lt_of_le_of_lt (by positivity) h₀
 let κ:ℚ:=max 47215 ((hazard u:ℚ)*y/e)
 have hk:47215≤κ:=le_max_left ..
 have hk':0<κ:=lt_of_lt_of_le (by norm_num) hk
 refine⟨κ,923/κ,y/923,hk,by positivity,by linarith only[h₀],by linarith only[h₁],
  ?_,?_,?_,slashF h.step h.above he h.gain h.bend⟩
 · field_simp
 · field_simp
 · have he':(0:ℚ)<e:=by exact_mod_cast he
   have hz:(hazard u:ℚ)*y≤κ*e:=(div_le_iff₀ he').mp (le_max_right ..)
   field_simp
   linarith only[hz]
open Tests
variable{μ τ:ℚ}
theorem SlashF.toll(hp:core b u)(hl:l<18000000)(hμ:0<μ)(hk₀:0<k)(hk:k<τ)
  (hh:SlashF (fuel σ b u) (both σ b u a w l) (drift σ b u l) k μ τ):
  Deck.sharpened l k μ τ (cost σ b u a w) (cost σ b u (b-1) (u-2)) ≤
   1000000*((fuel σ b u:ℚ)+18):=by
 let x:ℚ:= ⌈τ⌉₊
 let D:=μ*Gauge.shiftWidth μ τ k*(τ-k)
 have hτ:=(Nat.cast_nonneg _).trans_lt hk
 have hx:0≤x:=by unfold x;positivity
 have hD:0<D:=mul_pos (mul_pos hμ
  (Gauge.shiftWidth_pos μ hτ (by exact_mod_cast hk₀:(0:ℚ)<k))) (sub_pos.mpr hk)
 have h₀:2*(l:ℚ)*cost σ b u a w≤1000000*(both σ b u a w l:ℚ):=by
  unfold both
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (price_le (σ:=σ) hp a w)
   (show(0:ℚ)≤2*l by positivity)]
 have h₁:x*l*cost σ b u (b-1) (u-2)≤1000000*x*(drift σ b u l:ℚ):=by
  unfold drift billRate
  push_cast
  linarith only[mul_le_mul_of_nonneg_left (price_le (σ:=σ) hp (b-1) (u-2))
   (show(0:ℚ)≤x*l by positivity)]
 have h₂:(l:ℚ)≤18000000:=by exact_mod_cast hl.le
 have hx':x≤τ+1:=(Nat.ceil_lt_add_one hτ.le).le
 have hm:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
  (by norm_num:(0:ℚ)≤1000000)) (Nat.cast_nonneg (drift σ b u l))
 have h₃:=add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
  (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
 refine h₃.trans ?_
 have he:(1000000*(both σ b u a w l:ℚ)+1000000*(τ+1)*(drift σ b u l:ℚ))/(τ*τ) =
   1000000*(((both σ b u a w l:ℚ)+drift σ b u l)/(τ*τ)+(drift σ b u l:ℚ)/τ):=by
  field_simp
 <;>ring
 rw[he,mul_div_assoc]
 change ((both σ b u a w l:ℚ)+drift σ b u l)/(τ*τ)+(drift σ b u l:ℚ)/τ+(both σ b u a w l:ℚ)/D<_ at hh
 linarith only[hh]
def SuitableF(σ:Scheme)(b u a w l e q t r:ℕ):= ∃(k:ℕ)(y:ℚ),
 q*t<6*stride σ*(k+1)∧y<r+1∧OfferF σ b u a w l e k y
end Aster71.Swell.Affine
end
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.Affine
variable{σ:Scheme}
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable{x y:ℕ}{xs:List Node}
theorem OfferF.segment(he:0<e)(hi:i<j)(hx:x≤y)(hk:k≤j)
  (h₀:OfferF σ b u a w l e i x)(h₁:OfferF σ b u a w l e j y):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
   OfferF σ b u a w l e s z:=by
 by_cases h:k≤ i
 · refine⟨i,x,h,?_,h₀⟩
   rw[Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
   linarith
 have hp:0<j-i:=Nat.sub_pos_of_lt hi
 let θ:ℚ:=(k-i:ℕ)/(j-i:ℕ)
 have hD:(0:ℚ)<(j-i:ℕ):=by exact_mod_cast hp
 have ht:0≤θ:=by unfold θ;positivity
 have ht':θ≤1:=by
  rw[show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
  exact_mod_cast (Nat.sub_le_sub_right hk i)
 have hI:blend θ i j=k:=by
  have hd:(0:ℚ)<(j:ℚ)-i:=sub_pos.mpr (by exact_mod_cast hi)
  unfold blend θ
  rw[Nat.cast_sub (by omega:i≤k),Nat.cast_sub hi.le]
  field_simp
  ring
 have hY:blend θ x y=(x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ):=by
  unfold blend θ
  rw[Nat.cast_mul,Nat.cast_sub hx]
  ring
 refine⟨k,blend θ x y,le_rfl,?_,hI ▸ OfferF.interpolate ht ht' he h₀ h₁⟩
 rw[hY,Nat.cast_add,add_assoc]
 exact add_lt_add_right (rounded _ _ hp) _
end Aster71.Swell.Affine
end
end TiltTurn
section TiltCard
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Aster71.Swell.Affine
variable{σ:Scheme}
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
variable{x y:ℕ}{xs:List Node}
def pairTest(σ:Scheme)(b u a w l e i x j y:ℕ):=
 (nodeTest σ b u a w l e i x && nodeTest σ b u a w l e j y) ||
 (nodeTestF σ b u a w l e i x && nodeTestF σ b u a w l e j y)
def chainMix(σ:Scheme)(b u a w l e i x:ℕ):List Node→Bool
 | []=>decide (u*w/(6*stride σ)≤ i) &&
   (nodeTest σ b u a w l e i x || nodeTestF σ b u a w l e i x)
 | ⟨j,y⟩ :: xs=>decide (i<j∧x≤y) && pairTest σ b u a w l e i x j y &&
   chainMix σ b u a w l e j y xs
theorem march_mix(he:0<e)(hk:k≤u*w/(6*stride σ))
  (h:chainMix σ b u a w l e i x xs=true):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<(march k i x xs:ℚ)+1 ∧
   (Offer σ b u a w l e s z∨OfferF σ b u a w l e s z):=by
 induction xs generalizing i x with
 | nil=>
  rw[chainMix,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  refine⟨i,x,hk.trans h.1,by rw[march];linarith,?_⟩
  exact h.2.imp (node_sound he) (node_soundF he)
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  rw[chainMix,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨hi,hx⟩,hj⟩,hh⟩:=h
  rw[march]
  split
  next hkj=>
   rw[pairTest,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
   rcases hj with h₀|h₁
   · obtain⟨s,z,hk,hz,ho⟩:=Offer.segment he hi hx hkj (node_sound he h₀.1) (node_sound he h₀.2)
     exact⟨s,z,hk,hz,Or.inl ho⟩
   obtain⟨s,z,hk,hz,ho⟩:=OfferF.segment he hi hx hkj (node_soundF he h₁.1) (node_soundF he h₁.2)
   exact⟨s,z,hk,hz,Or.inr ho⟩
  exact ih hh
def Mixed(σ:Scheme)(b u a w l e q t r:ℕ):=
 Suitable σ b u a w l e q t r∨SuitableF σ b u a w l e q t r
theorem bdr_mix(he:0<e)(hq:q≤u)(ht:t≤w)
  (h:chainMix σ b u a w l e i x xs=true):
  Mixed σ b u a w l e q t (march (q*t/(6*stride σ)) i x xs):=by
 obtain⟨s,z,hs,hz,hh⟩:=march_mix he
  (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h
 have hr:0<6*stride σ:=by unfold stride;split_ifs<;>decide
 have hx:q*t<6*stride σ*(s+1):=by
  rw[Nat.mul_comm (6*stride σ)]
  exact(Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)
 exact hh.imp (fun h=>⟨s,z,hx,hz,h⟩) (fun h=>⟨s,z,hx,hz,h⟩)
def pageMix(σ:Scheme)(b u a w l e i x:ℕ)(xs:List Node):=
 decide (floorCash u≤fuel σ b u∧b*a<2130706433∧a≤l∧l<18000000 ∧
  0<e∧w≤a∧w-u≤a-b) && chainMix σ b u a w l e i x xs
end Aster71.Swell.Affine
end
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Affine
variable{σ:Scheme}
open Finset Banner
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}{cuts:List ℕ}{xs:List Node}
structure Basics(σ:Scheme) (b u a w l e:ℕ):Prop where
 floor:floorCash u≤fuel σ b u
 small:b*a<2130706433
 labels:a≤l
 bound:l<18000000
 positive:0<e
 large:w≤a
 residual:w-u≤a-b
theorem page_basic(h:pageMix σ b u a w l e i x xs=true):
  Basics σ b u a w l e∧chainMix σ b u a w l e i x xs=true:=by
 rw[pageMix,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩:=h
 exact⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩
structure CardD(σ:Scheme) (b u a w z p r l e c:ℕ):Prop extends Basics σ b u a w l e where
 rule:r=2∨r=3
 supply:OrderedD b a w z p r→ ∃f:ℕ→ℕ,
  (∑t∈range (w+1),DoubleCut.incrementC a w z p r b u (2*r) t*f t)≤c ∧
   ∀t≤w,Mixed σ b u a w l e u t (f t)
def widen(d:ℕ)(xs:List Node):=xs.map fun v=>(⟨d*v.step,v.level⟩:Node)
theorem march_at_least(hs:chainMix σ b u a w l e i x xs=true):
  x≤ march t (d*i) x (widen d xs):=by
 induction xs generalizing i x with
 | nil=>simp[widen,march]
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  rw[chainMix,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hs
  change x≤ march t (d*i) x (⟨d*j,y⟩ :: widen d xs)
  rw[march]
  split
  · exact Nat.le_add_right ..
  exact hs.1.1.2.trans (ih hs.2)
theorem stretch(hd:0<d)(hs:chainMix σ b u a w l e i x xs=true):
  march (t/d) i x xs≤ march t (d*i) x (widen d xs):=by
 induction xs generalizing i x with
 | nil=>simp[widen,march]
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  rw[chainMix,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hs
  obtain⟨⟨⟨hi,hx⟩,_⟩,hh⟩:=hs
  change march (t/d) i x (⟨j,y⟩ :: xs)≤ march t (d*i) x (⟨d*j,y⟩ :: widen d xs)
  rw[march,march]
  by_cases hj:t≤d*j
  · have hq:t/d≤j:=(Nat.div_le_div_right hj).trans (by rw[Nat.mul_div_cancel_left _ hd])
    rw[if_pos hj,if_pos hq]
    apply Nat.add_le_add_left
    rw[←Nat.mul_sub,Nat.le_div_iff_mul_le (Nat.mul_pos hd (by omega))]
    have ha:=Nat.div_mul_le_self ((t/d-i)*(y-x)) (j-i)
    have hb:(t/d-i)*d≤t-d*i:=by
     rw[Nat.sub_mul,Nat.mul_comm i d]
     exact Nat.sub_le_sub_right (Nat.div_mul_le_self t d) _
    calc
     _=((t/d-i)*(y-x)/(j-i)*(j-i))*d:=by ring
     _≤((t/d-i)*(y-x))*d:=Nat.mul_le_mul_right _ ha
     _=(t/d-i)*d*(y-x):=by ring
     _≤_:=Nat.mul_le_mul_right _ hb
  rw[if_neg hj]
  split
  next ht=>
   apply le_trans _ (march_at_least hh)
   have he:=Nat.sub_le_sub_right ht i
   have hq:(t/d-i)*(y-x)/(j-i)≤y-x:=
    (Nat.div_le_div_right (Nat.mul_le_mul_right _ he)).trans (by rw[Nat.mul_div_cancel_left _ (by clear * - hi he; omega)])
   omega
  exact ih hh
end Aster71.Swell.Affine
end
end TiltCard
end
section
section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.Affine
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}
variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}
open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}
open Koala73.Protocol
open Layers Census
variable{ι:Coord}{ν:Coord →₀ ℕ}
variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}
variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}
open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)
variable{σ:Scheme}
open Plane
structure Path(σ:Scheme) (φ:MvPolynomial Coord E →ₐ[E] Φ) (δ:Derivation ℤ Φ Φ)
  (d₀:Derivation ℤ E E)(H:MvPolynomial Coord E)(b:ℕ):Prop where
 follows:Follows φ H d₀ δ
 mult:Plane.Multiplicity φ δ (stride σ)
 rapid:σ.2=true→ ∃R V,Quick d₀ H R V
  (horizontalFast σ.1.1 σ.1.2.1 σ.1.2.2 b) (verticalFast σ.1.2.1 σ.1.2.2)
 low:8≤b
 high:b≤17
theorem disc_degree(hh:DoubleCut.topPair H=2):
  (middle H^2-pderiv 3 (pderiv 3 H)*rootPart H).degreeOf 2≤2:=by
 have hw:WeightCap DoubleCut.tag 2 H:=Finset.sup_le_iff.mp hh.le
 obtain⟨ha,hb,hc⟩:=quad_ranges hw Dp
 have he:WeightCap DoubleCut.tag 2 (middle H^2-pderiv 3 (pderiv 3 H)*rootPart H):=by
  rw[sq]
  exact(hb.mul hb).sub (ha.mul hc)
 apply degreeOf_le_iff.mpr
 intro ν hν
 have hh:=he ν hν
 rw[DoubleCut.tag_eq] at hh
 omega
theorem choice(χ:ℕ)(hχ:χ<30){r₂:ℕ}(htop:DoubleCut.topPair H=r₂)(hh:Full family J H b 6 I₀)(g:Concrete k₀ family J)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (hc:H.degreeOf 3=2)(hn:pderiv 3 (pderiv 3 H)≠0)
  (hl:8≤b)(hu:b≤17)
  (hlow:r₂=2→(χ=14∨χ=15∨χ=24)→ b=12→ WeightCap Bevel.slope 15 H)
  (hlow13:r₂=2→χ=24→ b=13→ WeightCap Bevel.slope 16 H):
  ∃(q m:Bool) (δ:Derivation ℤ Φ Φ),Path ((χ,r₂,if q=true∧r₂=2 then m else false),q) φ δ g.d H b:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 by_cases hm:Plane.Multiplicity φ δ 2
 · exact⟨false,false,δ,hd,by simpa[stride,Nat.not_le_of_lt hχ] using hm,fun h=>by contradiction,hl,hu⟩
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨z,hz,ht,hs⟩:∃z,δ z=0∧Transcendental (base φ 2) z ∧
   Plane.axis φ 2∈IntermediateField.adjoin (base φ 2) {z}:=by
  by_contra! h
  exact hm (Plane.double h)
 obtain⟨D₀,hflow,hhz⟩:=Plane.has_flow hd hsep
 have hw:WeightCap Fin.val 6 H:=Finset.sup_le_iff.mp hh.index.le
 by_cases hr:r₂=2
 · rw[hr] at htop ⊢
   by_cases ht₀:(χ=14∨χ=15∨χ=24)∧b=12
   · obtain⟨R,V,s,t,hq,hw'⟩:=hflow.edge hφ hf hsep hc hn
      (hhz _ hz) ht hs hw hh.degree.le hl (hu.trans Dp) ht₀.2 (hlow hr ht₀.1 ht₀.2) (disc_degree htop)
     rcases hw' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
     · refine⟨true,false,δ,hd,Plane.single φ δ,fun _=>⟨R,V,?_⟩,hl,hu⟩
       rw[ht₀.2] at hq
       rcases ht₀.1 with hx|hx|hx<;>rw[hx,ht₀.2]<;>exact hq
     refine⟨true,true,δ,hd,Plane.single φ δ,fun _=>⟨R,V,?_⟩,hl,hu⟩
     rw[ht₀.2] at hq
     rcases ht₀.1 with hx|hx|hx<;>rw[hx,ht₀.2]<;>exact hq
   by_cases ht13:χ=24∧b=13
   · obtain⟨R,V,s,t,hq,hw'⟩:=hflow.edge13 hφ hf hsep hc hn
      (hhz _ hz) ht hs hw hh.degree.le hl (hu.trans Dp) ht13.2 (hlow13 hr ht13.1 ht13.2) (disc_degree htop)
     rcases hw' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
     · refine⟨true,false,δ,hd,Plane.single φ δ,fun _=>⟨R,V,?_⟩,hl,hu⟩
       rw[ht13.2] at hq
       rw[ht13.1,ht13.2]<;>exact hq
     refine⟨true,true,δ,hd,Plane.single φ δ,fun _=>⟨R,V,?_⟩,hl,hu⟩
     rw[ht13.2] at hq
     rw[ht13.1,ht13.2]<;>exact hq
   obtain⟨R,V,s,t,hq,hw'⟩:=hflow.quick hφ hf hsep hc hn
    (hhz _ hz) ht hs hw hh.degree.le hl (hu.trans Dp) (disc_degree htop)
   rcases hw' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · refine⟨true,false,δ,hd,Plane.single φ δ,fun _=>⟨R,V,?_⟩,hl,hu⟩
     simpa[horizontalFast,verticalFast,ht₀,ht13,max_eq_right (by clear * - hl hu; omega:3≤3*b-5)] using hq
   refine⟨true,true,δ,hd,Plane.single φ δ,fun _=>⟨R,V,?_⟩,hl,hu⟩
   simpa[horizontalFast,verticalFast,ht₀,ht13,max_eq_right (by clear * - hl hu; omega:3≤2*b-5)] using hq
 by_cases hp3:r₂=3∧12≤b
 · obtain⟨R,V,hq⟩:=hflow.cubic hφ hf hsep hc hn
    (hhz _ hz) ht hs hw hh.degree.le hl (hu.trans Dp) hp3.2 (htop.trans hp3.1)
   refine⟨true,false,δ,hd,Plane.single φ δ,fun _=>⟨R,V,?_⟩,hl,hu⟩
   simpa[horizontalFast,verticalFast,hp3.1,hp3.2,max_eq_right (by clear * - hl hu hp3; omega:3≤3*b-10)] using hq
 by_cases hp9:r₂=3∧9≤b
 · obtain⟨R,V,hq⟩:=hflow.cubicLow hφ hf hsep hc hn
    (hhz _ hz) ht hs hw hh.degree.le hl (hu.trans Dp) hp9.2 (htop.trans hp9.1)
   refine⟨true,false,δ,hd,Plane.single φ δ,fun _=>⟨R,V,?_⟩,hl,hu⟩
   simpa[horizontalFast,verticalFast,hp9.1,hp9.2,show ¬12≤b by omega,max_eq_right (by clear * - hl hu hp9; omega:3≤3*b-9)] using hq
 obtain⟨R,V,hq⟩:=hflow.rapid hφ hf hsep hc hn
  (hhz _ hz) ht hs hw hh.degree.le hl (hu.trans Dp)
 refine⟨true,false,δ,hd,Plane.single φ δ,fun _=>⟨R,V,hq.lower,?_,?_,hq.regular,hq.contact⟩,hl,hu⟩
 · simpa[horizontalFast,hr,hp3,hp9,max_eq_right (by omega:3≤3*b-5)] using hq.first
 simpa[verticalFast,hr] using hq.second
theorem rapid_rates{χ r₂:ℕ}{m:Bool}{R V:MvPolynomial Coord E}
  (h:Full family J H b 6 I₀)(g:Concrete k₀ family J)
  (hx:Tile B₁ (horizontalFast χ r₂ m b) (verticalFast r₂ m))
  (ht:60000000000000000≤I₀.card)(hr:ShortEq k₀ H)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hq:Quick g.d H R V (horizontalFast χ r₂ m b) (verticalFast r₂ m))(hl:8≤b)(hu:b≤17):
  B₁.Scene H I₀ J (fun _=>1) (((fastWage (b*horizontalFast χ r₂ m b):ℕ):ℚ)^2/(6:ℚ)^2) (117717/(6:ℚ)):=by
 have hl₀:2≤verticalFast r₂ m:=by unfold verticalFast;split_ifs<;>omega
 have hs₀:verticalFast r₂ m≤horizontalFast χ r₂ m b:=by unfold verticalFast horizontalFast;split_ifs<;>omega
 have hu₀:horizontalFast χ r₂ m b≤3*b-5:=by unfold horizontalFast;split_ifs<;>omega
 have hm:=h.model hx.toRoom
 have h₁:∀z∈I₀,H∈thick (J z) 1:=fun z hz=>by
  rw[thick_one,aeval_eq_eval];exact h.vanishes z hz
 have h₂:0<∑_z∈I₀,(1:ℕ):=by simpa using card_pos.mpr h.nonempty
 have hj:=g.jets_at h.inside
 have h₂':=hj.rapid_surface g.properties g.rates ht h.prime hr h.vanishes he hx.speed hm.law
  hq hu he₂ hl₀ hs₀ hu₀
  (fastWage_bound _ ((Nat.mul_le_mul hu (show horizontalFast χ r₂ m b≤46 by omega)).trans Dp))
 have hw':=fastWage_pos (b*horizontalFast χ r₂ m b)
 refine⟨h.prime,hx.toStandard,h₁,h₂,h₂',?_,by positivity,by positivity⟩
 have hquick:=fun z hz=>hq.samples (hj.aligned z hz) (h.vanishes z hz) (he z hz) (he₂ z hz)
 have hc':=(swift g.d R V).onCurve hquick hj.init hj.constant hj.unit hj.char hj.fresh
  hj.inside hj.inj hx.speed.pos (by rw[hx.speed.first];exact hq.first)
   (by rw[hx.speed.second];exact hq.second) hx.speed.horizontal hx.speed.vertical
 have hb:=g.rates.bounds
 have hc:RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _=>1) 1 ((g.rate.c:ℚ)/6):=by
  refine hc'.all g.rates (by clear * - hb; omega) (by omega) ?_
  simpa only[Motion.flow,swift,eval_X] using hj.values
 have hn:g.rate.c≤117717:=by omega
 exact hc.mono (by gcongr;exact_mod_cast hn)
theorem fuel_le(hx:floorCash u₁≤fuel σ b u₁):
  1000000*((fuel σ b u₁:ℚ)+18)+Layers.discard b u₁≤budget σ b u₁:=by
 have h:720*(1000000*(fuel σ b u₁+18))+Tests.fee b u₁ b u₁≤720*budget σ b u₁:=by
  unfold fuel at *
  unfold floorCash at hx
  split at hx<;>omega
 have h':720*(1000000*((fuel σ b u₁:ℚ)+18))+(Tests.fee b u₁ b u₁:ℚ)≤720*(budget σ b u₁:ℚ):=by
  exact_mod_cast h
 rw[fee_eq] at h'
 unfold Layers.discard
 linarith only[h']
theorem clear_price(h:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:budget σ b u₁<I₀.card)(hx:floorCash u₁≤fuel σ b u₁):
  1000000*((fuel σ b u₁:ℚ)+18)<(clearSet H J I₀).card ∧
  60000000000000000≤(clearSet H J I₀).card ∧
   (vertical u₁≤7∨90000000000000000≤(clearSet H J I₀).card):=by
 have hs:=h.singular g.toSetup
 have hc:((I₀.filter (fun z=>eval (J z) (pderiv 3 H)=0)).card:ℚ) +
   (clearSet H J I₀).card=I₀.card:=by
  exact_mod_cast card_filter_add_card_filter_not (s:=I₀)
   (fun z=>eval (J z) (pderiv 3 H)=0)
 have ht:1000000*((fuel σ b u₁:ℚ)+18)<(clearSet H J I₀).card:=by
  have hv:(budget σ b u₁:ℚ)<I₀.card:=by exact_mod_cast hn
  linarith only[hs,hc,fuel_le hx,hv]
 refine⟨ht,?_⟩
 have h₁:1000000*(fuel σ b u₁+18)<(clearSet H J I₀).card:=by exact_mod_cast ht
 unfold floorCash at hx
 split at hx
 next he=>exact⟨by omega,Or.inl (by rw[he];decide)⟩
 exact⟨by omega,Or.inr (by omega)⟩
theorem regular(h:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:budget σ b u₁<I₀.card)(hx:floorCash u₁≤fuel σ b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (h₆:u₁=6)(hp₂:Path σ φ δ g.d H b)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom):
  ∃(B₁:Box Coord) (v₀:K→ Scale Φ),Tile B₁ (lengthX σ b u₁) (height σ u₁) ∧
   Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((wage σ b u₁:ℚ)^2) (117717/6):=by
 have hs:clearSet H J I₀⊆I₀:=filter_subset _ _
 have ht:=(clear_price h g hn hx).2
 have hh:=h.restrict hs (card_pos.mp (by have:=ht.1;omega))
 have he:∀z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0:=fun z hz=>(mem_filter.mp hz).2
 obtain⟨_,_,_,_,hv,hs',_⟩:=bounds hp
 have had:0<height σ u₁∧height σ u₁<lengthX σ b u₁:=by
  unfold height lengthX
  have:=hp₂.low
  unfold verticalFast horizontalFast
  split_ifs<;>omega
 obtain⟨B,hB⟩:=tile had.1 had.2
 have hT:B.Scene H (clearSet H J I₀) J (fun _=>1)
   (((wage σ b u₁:ℚ)^2)/(6:ℚ)^2) (117717/(6:ℚ)):=by
  unfold height lengthX at hB
  unfold wage lengthX
  split
  next ht'=>
   obtain⟨R,V,hq⟩:=hp₂.rapid ht'
   subst u₁
   rw[if_pos ht',if_pos ht'] at hB
   exact rapid_rates (χ:=σ.1.1) hh g hB ht.1 hr he (fun z hz=>he₂ z (hs hz)) hq hp₂.low hp₂.high
  next ht'=>
   rw[if_neg ht',if_neg ht'] at hB
   refine tile_rates hh g hp hB (by have:=ht.1;omega) ?_ hr he
   have hb:=hp₂.high
   rw[h₆]
   norm_num[vertical]
   omega
 obtain⟨v,hv⟩:=has_setting (A₀:=((wage σ b u₁:ℚ)^2)) (l₀:=6) hφ hf
  (h.model hB.toRoom) Dp (by simpa only[Nat.cast_ofNat] using hT) he
 exact⟨B,v,hB,hv⟩
theorem price_rule(hx:Tile B₁ (lengthX σ b u₁) (height σ u₁))(a w:ℕ):
  ticket B₁ 6 b u₁ ((wage σ b u₁:ℚ)^2) a w=cost σ b u₁ a w:=by
 unfold ticket Aster71.Layers.charge cost
 rw[hx.x,hx.y]
 unfold Census.mixed
 push_cast
 ring
theorem selectD{z₀ p₀ r₂:ℕ}(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:budget σ b u₁<I₀.card)(hx:floorCash u₁≤fuel σ b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (hpath:Path σ φ δ g.d H b)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
  (hM:r₂=2∨r₂=3)(hW:DoubleCut.spanIndex r₂ H=2*r₂)(h₆:u₁=6)
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:u₁*n<6*stride σ*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((fuel σ b u₁:ℚ)+18)<shared l k μ τ (cost σ b u₁ a w)
   (cost σ b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 have hd:=hpath.follows
 obtain⟨B,v,hB,hSet⟩:=regular hh g hn hx hp hr h₆ hpath he₂ hφ hf
 have hv:Plane.Multiplicity φ δ (stride σ):=hpath.mult
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hu':6*n<6*stride σ*(k+1):=by simpa only[h₆] using hu
 have hguard:=Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu' h₀ hroof hM hW
 have hfull:h∈Banner.roof φ l a w (w+1):=by
  refine(Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hroof
  intro F hF
  refine Banner.tail_mem.mpr fun x hx=> ?_
  obtain⟨h1,h2,_,_,_⟩:=DoubleCut.strip_memC.mp (DoubleCut.tail_memC.mp hF x hx)
  refine Banner.strip_mem.mpr ⟨h1,h2,?_⟩
  rw[Banner.tail_eq]
  rw[Contact.ord_eq] at h2
  clear * - h2; omega
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.combined hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hfull (hl.trans Dp) hμ hk hτ hguard
  hslant
 rw[price_rule hB,price_rule hB] at hsum
 exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum
theorem selectDF{z₀ p₀ r₂:ℕ}(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:budget σ b u₁<I₀.card)(hx:floorCash u₁≤fuel σ b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (hpath:Path σ φ δ g.d H b)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
  (hM:r₂=2∨r₂=3)(hW:DoubleCut.spanIndex r₂ H=2*r₂)(h₆:u₁=6)
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:u₁*n<6*stride σ*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((fuel σ b u₁:ℚ)+18)<sharpened l k μ τ (cost σ b u₁ a w)
   (cost σ b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 have hd:=hpath.follows
 obtain⟨B,v,hB,hSet⟩:=regular hh g hn hx hp hr h₆ hpath he₂ hφ hf
 have hv:Plane.Multiplicity φ δ (stride σ):=hpath.mult
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hu':6*n<6*stride σ*(k+1):=by simpa only[h₆] using hu
 have hguard:=Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu' h₀ hroof hM hW
 have hfull:h∈Banner.roof φ l a w (w+1):=by
  refine(Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hroof
  intro F hF
  refine Banner.tail_mem.mpr fun x hx=> ?_
  obtain⟨h1,h2,_,_,_⟩:=DoubleCut.strip_memC.mp (DoubleCut.tail_memC.mp hF x hx)
  refine Banner.strip_mem.mpr ⟨h1,h2,?_⟩
  rw[Banner.tail_eq]
  rw[Contact.ord_eq] at h2
  clear * - h2; omega
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.facet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hfull (hl.trans Dp) hμ hk₀ hk hτ hguard
  hslant
 rw[price_rule hB,price_rule hB] at hsum
 exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum
theorem choice7(χ:ℕ)(hχ:χ<30)(hW:Banner.width H=7)(hh:Full family J H b 7 I₀)(g:Concrete k₀ family J)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (hc:H.degreeOf 3=2)(hn:pderiv 3 (pderiv 3 H)≠0)
  (hl:8≤b)(hu:b≤17)
  :∃(q:Bool) (δ:Derivation ℤ Φ Φ),Path ((χ,4,true),q) φ δ g.d H b:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 by_cases hm:Plane.Multiplicity φ δ 2
 · exact⟨false,δ,hd,by simpa[stride,Nat.not_le_of_lt hχ] using hm,fun h=>by contradiction,hl,hu⟩
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨z,hz,ht,hs⟩:∃z,δ z=0∧Transcendental (base φ 2) z ∧
   Plane.axis φ 2∈IntermediateField.adjoin (base φ 2) {z}:=by
  by_contra! h
  exact hm (Plane.double h)
 obtain⟨D₀,hflow,hhz⟩:=Plane.has_flow hd hsep
 have hw:WeightCap Fin.val 7 H:=Finset.sup_le_iff.mp hh.index.le
 obtain⟨R,V,hq⟩:=hflow.rapid7 hφ hf hsep hc hn
  (hhz _ hz) ht hs hw hh.degree.le hW hl (hu.trans Dp)
 refine⟨true,δ,hd,Plane.single φ δ,fun _=>⟨R,V,?_⟩,hl,hu⟩
 simpa[horizontalFast,verticalFast,max_eq_right (by clear * - hl hu; omega:4≤3*b-5)] using hq
theorem rapid_rates7{χ r₂:ℕ}{m:Bool}{R V:MvPolynomial Coord E}
  (h:Full family J H b 7 I₀)(g:Concrete k₀ family J)
  (hx:Tile B₁ (horizontalFast χ r₂ m b) (verticalFast r₂ m))
  (ht:90000000000000000≤I₀.card)(hr:ShortEq k₀ H)
  (he:∀z∈I₀,eval (J z) (pderiv 3 H)≠0)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hq:Quick g.d H R V (horizontalFast χ r₂ m b) (verticalFast r₂ m))(hl:8≤b)(hu:b≤17):
  B₁.Scene H I₀ J (fun _=>1) (((fastWage (b*horizontalFast χ r₂ m b):ℕ):ℚ)^2/(6:ℚ)^2) (117717/(6:ℚ)):=by
 have hl₀:2≤verticalFast r₂ m:=by unfold verticalFast;split_ifs<;>omega
 have hs₀:verticalFast r₂ m≤horizontalFast χ r₂ m b:=by unfold verticalFast horizontalFast;split_ifs<;>omega
 have hu₀:horizontalFast χ r₂ m b≤3*b-5:=by unfold horizontalFast;split_ifs<;>omega
 have hm:=h.model hx.toRoom
 have h₁:∀z∈I₀,H∈thick (J z) 1:=fun z hz=>by
  rw[thick_one,aeval_eq_eval];exact h.vanishes z hz
 have h₂:0<∑_z∈I₀,(1:ℕ):=by simpa using card_pos.mpr h.nonempty
 have hj:=g.jets_at h.inside
 have h₂':=hj.rapid_surface7 g.properties g.rates ht h.prime hr h.vanishes he hx.speed hm.law
  hq hu he₂ hl₀ hs₀ hu₀
  (fastWage_bound _ ((Nat.mul_le_mul hu (show horizontalFast χ r₂ m b≤46 by omega)).trans Dp))
 have hw':=fastWage_pos (b*horizontalFast χ r₂ m b)
 refine⟨h.prime,hx.toStandard,h₁,h₂,h₂',?_,by positivity,by positivity⟩
 have hquick:=fun z hz=>hq.samples (hj.aligned z hz) (h.vanishes z hz) (he z hz) (he₂ z hz)
 have hc':=(swift g.d R V).onCurve hquick hj.init hj.constant hj.unit hj.char hj.fresh
  hj.inside hj.inj hx.speed.pos (by rw[hx.speed.first];exact hq.first)
   (by rw[hx.speed.second];exact hq.second) hx.speed.horizontal hx.speed.vertical
 have hb:=g.rates.bounds
 have hc:RateCap (B₁.chart E) (Ideal.span {H}) I₀ J (fun _=>1) 1 ((g.rate.c:ℚ)/6):=by
  refine hc'.all g.rates (by omega) (by omega) ?_
  simpa only[Motion.flow,swift,eval_X] using hj.values
 have hn:g.rate.c≤117717:=by omega
 exact hc.mono (by gcongr;exact_mod_cast hn)
theorem regular7(h:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:budget σ b u₁<I₀.card)(hx:floorCash u₁≤fuel σ b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (h₇:u₁=7)(hp₂:Path σ φ δ g.d H b)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom):
  ∃(B₁:Box Coord) (v₀:K→ Scale Φ),Tile B₁ (lengthX σ b u₁) (height σ u₁) ∧
   Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((wage σ b u₁:ℚ)^2) (117717/6):=by
 have hs:clearSet H J I₀⊆I₀:=filter_subset _ _
 have ht:=(clear_price h g hn hx).2
 have hh:=h.restrict hs (card_pos.mp (by have:=ht.1;omega))
 have he:∀z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0:=fun z hz=>(mem_filter.mp hz).2
 obtain⟨_,_,_,_,hv,hs',_⟩:=bounds hp
 have had:0<height σ u₁∧height σ u₁<lengthX σ b u₁:=by
  unfold height lengthX
  have:=hp₂.low
  unfold verticalFast horizontalFast
  split_ifs<;>omega
 obtain⟨B,hB⟩:=tile had.1 had.2
 have hT:B.Scene H (clearSet H J I₀) J (fun _=>1)
   (((wage σ b u₁:ℚ)^2)/(6:ℚ)^2) (117717/(6:ℚ)):=by
  unfold height lengthX at hB
  unfold wage lengthX
  split
  next ht'=>
   obtain⟨R,V,hq⟩:=hp₂.rapid ht'
   subst u₁
   rw[if_pos ht',if_pos ht'] at hB
   exact rapid_rates7 (χ:=σ.1.1) hh g hB (ht.2.resolve_left Dp) hr he (fun z hz=>he₂ z (hs hz)) hq hp₂.low hp₂.high
  next ht'=>
   rw[if_neg ht',if_neg ht'] at hB
   refine tile_rates hh g hp hB (by have:=ht.1;omega) ?_ hr he
   have hb:=hp₂.high
   rw[h₇]
   norm_num[vertical]
   omega
 obtain⟨v,hv⟩:=has_setting (A₀:=((wage σ b u₁:ℚ)^2)) (l₀:=6) hφ hf
  (h.model hB.toRoom) Dp (by simpa only[Nat.cast_ofNat] using hT) he
 exact⟨B,v,hB,hv⟩
theorem selectSeven(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:budget σ b u₁<I₀.card)(hx:floorCash u₁≤fuel σ b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (hpath:Path σ φ δ g.d H b)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hW:Banner.width H=u₁)(h₇:u₁=7)
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:u₁*n<6*stride σ*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((fuel σ b u₁:ℚ)+18)<shared l k μ τ (cost σ b u₁ a w)
   (cost σ b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 have hd:=hpath.follows
 obtain⟨B,v,hB,hSet⟩:=regular7 hh g hn hx hp hr h₇ hpath he₂ hφ hf
 have hv:Plane.Multiplicity φ δ (stride σ):=hpath.mult
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hu₀':Banner.width H*n<6*stride σ*(k+1):=by rw[hW];exact hu
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hu₀' h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.combined hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans Dp) hμ hk hτ hguard
  hslant
 rw[price_rule hB,price_rule hB] at hsum
 exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum
theorem selectSevenF(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:budget σ b u₁<I₀.card)(hx:floorCash u₁≤fuel σ b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (hpath:Path σ φ δ g.d H b)
  (he₂:∀z∈I₀,eval (J z) (pderiv 3 (pderiv 3 H))≠0)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈Banner.roof φ l a w (n+1))
  (hW:Banner.width H=u₁)(h₇:u₁=7)
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:u₁*n<6*stride σ*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((fuel σ b u₁:ℚ)+18)<sharpened l k μ τ (cost σ b u₁ a w)
   (cost σ b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 have hd:=hpath.follows
 obtain⟨B,v,hB,hSet⟩:=regular7 hh g hn hx hp hr h₇ hpath he₂ hφ hf
 have hv:Plane.Multiplicity φ δ (stride σ):=hpath.mult
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt Dp)
 rw[←hh.degree] at hsmall
 have hu₀':Banner.width H*n<6*stride σ*(k+1):=by rw[hW];exact hu
 have hguard:=Plane.guarded hφ hf hsep hd hb hsmall hv hu₀' h₀ hroof
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.facet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hroof (hl.trans Dp) hμ hk₀ hk hτ hguard
  hslant
 rw[price_rule hB,price_rule hB] at hsum
 exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum
end Aster71.Swell.Affine
end
end
end
section
noncomputable section
namespace Aster71.ClipLin
section
set_option backward.isDefEq.respectTransparency false
open Aster71.Clipped
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
open Aster71.Banner
variable{a b c d e f g h i j l m n p q r s t u v w z:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def stripC(a w z r:ℕ):=(Contact.entries a w z).filter (fun x=>Banner.tailLin x<r)
def tailBoxC(E:Type)[Field E](a w z r:ℕ):=
 restrictSupport E (↑(stripC a w z r):Set Shape)
theorem strip_memC:x∈stripC a w z r↔x.degree≤a∧ord x≤w∧x 3≤z∧Banner.tailLin x<r:=by
 rw[stripC,mem_filter,entry,ord_eq]
 omega
theorem tail_memC:F∈tailBoxC E a w z r↔ ∀x∈F.support,x∈stripC a w z r:=
 mem_restrictSupport_iff E
theorem tail_monoC(a w z:ℕ):Monotone (tailBoxC E a w z):=by
 intro r s hrs F hF
 refine tail_memC.mpr fun x hx=> ?_
 obtain⟨hx,hh,hz,ht⟩:=strip_memC.mp (tail_memC.mp hF x hx)
 exact strip_memC.mpr ⟨hx,hh,hz,ht.trans_le hrs⟩
theorem tail_iffC(hn:F≠0):F∈tailBoxC E a w z r↔
  F.totalDegree≤a∧idx F≤w∧endWeight F≤z∧widthLin F<r:=by
 rw[tail_memC]
 constructor
 · intro h
   obtain⟨x,hx,hg⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y=>Finsupp.weight scaleLin y)
   refine⟨Finset.sup_le fun x hx=>(strip_memC.mp (h x hx)).1,
    Finset.sup_le fun x hx=>(strip_memC.mp (h x hx)).2.1,?_,?_⟩
   · exact Finset.sup_le fun x hx=>(tag_eq x).le.trans (strip_memC.mp (h x hx)).2.2.1
   rw[widthLin,weightedTotalDegree,hg]
   exact(strip_memC.mp (h x hx)).2.2.2
 rintro ⟨ha,hw,hz,hr⟩ x hx
 exact strip_memC.mpr ⟨(le_totalDegree hx).trans ha,(highest Fin.val F _ hx).trans hw,
  (tag_eq x).symm.le.trans ((highest tag F _ hx).trans hz),
  (highest scaleLin F _ hx).trans_lt hr⟩
instance tail_finite_spaceC:Module.Finite E (tailBoxC E a w z r):=
 Module.Finite.of_basis (basisRestrictSupport E _)
theorem tail_sizeC(E:Type)[Field E](a w z r:ℕ):
  finrank E (tailBoxC E a w z r)=(stripC a w z r).card:=by
 rw[tailBoxC,finrank_eq_card_basis (basisRestrictSupport E _)]
 exact Fintype.card_coe _
end
section
set_option backward.isDefEq.respectTransparency false
open Aster71.Clipped
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
section
open Aster71.Banner
variable{a b c d e f g h i j l m n p q r s t u v w z:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def residualTailC(H:MvPolynomial Coord E)(a w z r:ℕ):=
 tailBoxC E (a-H.totalDegree) (w-idx H) (z-1) (r-widthLin H)
def tailViewC(φ:MvPolynomial Coord E →ₐ[E] L)(a w z r:ℕ):=
 (tailBoxC E a w z r).map φ.toLinearMap
instance view_finiteC:Module.Finite E (tailViewC φ a w z r):=by
 unfold tailViewC
 infer_instance
theorem tail_productC(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)(ht:endWeight H=1)(hz:1≤z):
  H*F∈tailBoxC E a w z r↔F∈residualTailC H a w z r:=by
 by_cases he:F=0
 · rw[he,mul_zero]
   exact iff_of_true (zero_mem _) (zero_mem _)
 rw[tail_iffC (mul_ne_zero hh he),residualTailC,tail_iffC he,totalDegree_mul_of_isDomain hh he,
  idx,widthLin,endWeight,weight_mul _ hh he,weight_mul _ hh he,weight_mul _ hh he]
 simp only[idx,widthLin,endWeight] at ht hu ⊢
 clear * - hb hu ht hz; omega
theorem tail_kernelC(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)(ht:endWeight H=1)(hz:1≤z)
  (r:ℕ):tailBoxC E a w z r⊓LinearMap.ker φ.toLinearMap =
   (residualTailC H a w z r).map (LinearMap.mulLeft E H):=by
 ext F
 rw[Submodule.mem_inf,LinearMap.mem_ker]
 change F∈tailBoxC E a w z r∧φ F=0↔_
 rw[hp F]
 constructor
 · rintro ⟨hF,G,rfl⟩
   exact⟨G,(tail_productC hh hb hu ht hz).mp hF,rfl⟩
 rintro ⟨G,hG,rfl⟩
 exact⟨(tail_productC hh hb hu ht hz).mpr hG,dvd_mul_right _ G⟩
theorem tail_rank_sumC(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)(ht:endWeight H=1)(hz:1≤z)
  (r:ℕ):finrank E (tailViewC φ a w z r)+(stripC (a-H.totalDegree) (w-idx H) (z-1) (r-widthLin H)).card =
   (stripC a w z r).card:=by
 have hx:Function.Injective (LinearMap.mulLeft E H):=fun _ _ he=>mul_left_cancel₀ hh he
 have hg:=(φ.toLinearMap.domRestrict (tailBoxC E a w z r)).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,tail_kernelC hp hh hb hu ht hz,inj_map_dim _ hx,
  residualTailC,tail_sizeC,tail_sizeC] at hg
 exact hg
end
section
open Aster71.Banner
variable{a b c d e f g h i j l m n p q r s t u v w z:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def rowC(a w z q t:ℕ):=(Contact.entries a w z).filter (fun x=>Banner.tailLin x+q=t)
theorem row_splitC(a w z q t:ℕ):
  (stripC a w z (t+1-q)).card=(stripC a w z (t-q)).card+(rowC a w z q t).card:=by
 have he:stripC a w z (t+1-q)=stripC a w z (t-q) ∪ rowC a w z q t:=by
  ext x
  by_cases hx:x∈Contact.entries a w z<;>simp[rowC,stripC,hx]<;>omega
 rw[he,card_union_of_disjoint]
 rw[disjoint_left]
 intro x hx hx'
 have h₁:=(mem_filter.mp hx).2
 have h₂:=(mem_filter.mp hx').2
 omega
theorem view_monoC(φ:MvPolynomial Coord E →ₐ[E] L)(a w z:ℕ):
  Monotone (tailViewC φ a w z):=
 fun _ _ hrs=>Submodule.map_mono (tail_monoC a w z hrs)
theorem view_startC(φ:MvPolynomial Coord E →ₐ[E] L)(a w z:ℕ):
  tailViewC φ a w z 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨F,hF,rfl⟩
 have hz:F=0:=by
  by_contra he
  exact Nat.not_lt_zero _ ((tail_iffC he).mp hF).2.2.2
 rw[hz,map_zero]
 exact zero_mem _
def incrementC(a w z b u q t:ℕ):=(rowC a w z 0 t).card-(rowC (a-b) (w-u) (z-1) q t).card
theorem view_incrementC(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(ht:endWeight H=1)(hz:1≤z)(t:ℕ):
  finrank E (tailViewC φ a w z (t+1))=finrank E (tailViewC φ a w z t)+
   incrementC a w z H.totalDegree (idx H) (widthLin H) t ∧
  (rowC (a-H.totalDegree) (w-idx H) (z-1) (widthLin H) t).card≤(rowC a w z 0 t).card:=by
 have hm:=Submodule.finrank_mono (view_monoC φ a w z (Nat.le_succ t))
 rw[Nat.succ_eq_add_one] at hm
 have h₁:=tail_rank_sumC hp hh hb hu ht hz t
 have h₂:=tail_rank_sumC hp hh hb hu ht hz (t+1)
 have he:=row_splitC a w z 0 t
 rw[Nat.sub_zero,Nat.sub_zero] at he
 rw[row_splitC,he] at h₂
 unfold incrementC
 clear * - hm h₁ h₂; omega
def roofC(φ:MvPolynomial Coord E →ₐ[E] L)(l a w z t:ℕ):=
 Banner.palette l (tailViewC φ a w z t)
theorem roof_monoC(φ:MvPolynomial Coord E →ₐ[E] L)(l a w z:ℕ):
  Monotone (roofC φ l a w z):=fun _ _ ht=>palette_mono le_rfl (view_monoC φ a w z ht)
theorem roof_startC(φ:MvPolynomial Coord E →ₐ[E] L)(l a w z:ℕ):roofC φ l a w z 0=⊥ := by
 apply eq_bot_iff.mpr
 intro P hP
 rw[Submodule.mem_bot]
 rw[roofC,view_startC] at hP
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(mem_palette.mp hP).2 i
instance roof_finiteC:Module.Finite E (roofC φ l a w z t):=palette_finite
theorem roof_incrementC(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(ht:endWeight H=1)(hz:1≤z)(l t:ℕ):
  finrank E (roofC φ l a w z (t+1))=finrank E (roofC φ l a w z t)+
   (l+1)*incrementC a w z H.totalDegree (idx H) (widthLin H) t:=by
 rw[roofC,roofC,palette_dim,palette_dim,(view_incrementC hp hh hb hu ht hz t).1,mul_add]
end
end
section
open Aster71.Clipped Aster71.Banner Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E L:Type} [Field k][Field E][Field L][Algebra E L]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {P:Labels k}{a w z l t:ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem project_capC(φ:MvPolynomial Coord E →ₐ[E] L)(hP:P∈rackC k l a w z):
  Banner.project k φ P∈roofC φ l a w z (w+1):=by
 obtain⟨hd,hf⟩:=in_rackC.mp hP
 refine mem_palette.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i=> ?_⟩
 rw[project_coeff]
 refine⟨toE (P.coeff i),?_,rfl⟩
 apply tail_memC.mpr
 intro x hx
 rw[Raw.base_support] at hx
 obtain⟨ha,hw,hz⟩:=entry.mp (mem_box.mp (hf i) _ hx)
 exact strip_memC.mpr ⟨ha,hw,hz,by rw[tail_eqLin];rw[ord_eq] at hw;clear * - hw; omega⟩
theorem widen_roof(φ:MvPolynomial Coord E →ₐ[E] L):
  roofC φ l a w z t≤roofLin φ l a w t:=by
 refine palette_mono le_rfl (Submodule.map_mono ?_)
 intro F hF
 refine tail_memLin.mpr fun x hx=> ?_
 obtain⟨hd,hw,_,ht⟩:=strip_memC.mp (tail_memC.mp hF _ hx)
 exact strip_memLin.mpr ⟨hd,hw,ht⟩
end
end Aster71.ClipLin
end
section
/-! Count tail slices by parametrizing the second and third derivative exponents. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.ClipLinRows
open Aster71.LinearRows
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w z:ℕ}
open Contact Biv Koala73.Geometry.Halyard71
def tails(w z t:ℕ):=(sheets w).filter (fun x=>x.2.2.1≤z∧x.2.1+2*x.2.2.1=t)
theorem slices(a w z q t:ℕ):
  (ClipLin.rowC a w z q t).card =
   if q≤t then ∑x∈tails w z (t-q),(a+1-prefixDegree x) else 0:=by
 by_cases hq:q≤t
 · rw[ite_eq_left hq]
   let f (x:Shape):=if x 3≤z∧Banner.tailLin x+q=t then 1 else 0
   have he:(ClipLin.rowC a w z q t).card= ∑x∈Contact.entries a w w,f x:=by
    have hf:ClipLin.rowC a w z q t =
      (Contact.entries a w w).filter (fun x=>x 3≤z∧Banner.tailLin x+q=t):=by
     ext x
     simp only[ClipLin.rowC,mem_filter,entry,ord_eq]
     constructor<;>intro h<;>omega
    rw[hf,card_filter]
   rw[he,tails,sum_filter]
   refine sheet_transfer a w _ _ fun b c d s _=> ?_
   simp_rw [f,Banner.tail_eqLin]
   change ∑_∈range (a+1-(b+c+d)),(if d≤z∧c+2*d+q=t then 1 else 0) =
    (if d≤z∧c+2*d=t-q then a+1-(b+c+d) else 0)
   simp[show(c+2*d+q=t)=(c+2*d=t-q) from propext (by clear * - hq; omega)]
 · rw[ite_eq_right hq,card_eq_zero]
   exact eq_empty_of_forall_notMem fun x hx=>
    hq (by rw[←(mem_filter.mp hx).2];exact Nat.le_add_left ..)
theorem descending{f:ℕ→ℕ}(h:∀j<n,2*f j+2*j=k+(n-1)):
  2*∑j∈range n,f j=n*k:=by
 have he: ∑j∈range n,(2*f j+2*j)= ∑_∈range n,(k+(n-1)):=
  sum_congr rfl fun j hj=>h j (mem_range.mp hj)
 rw[sum_add_distrib,←mul_sum,←mul_sum,mul_comm 2 (∑j∈range n,j),
  sum_range_id_mul_two,sum_const,card_range,smul_eq_mul,mul_add] at he
 exact Nat.add_right_cancel he
def bound(z t:ℕ):=min (t/2) z
theorem bound_le(z t:ℕ):bound z t≤z:=min_le_right _ _
theorem bound_mul(z t:ℕ):2*bound z t≤t:=by
 unfold bound
 omega
theorem le_bound{d z t:ℕ}(h₀:d≤z)(h₁:2*d≤t):d≤bound z t:=by
 unfold bound
 omega
def length(w z t:ℕ):=min (bound z t+1) (w+bound z t+1-2*t)
def rem(w z t:ℕ):=w+bound z t-2*t
def cut(z t:ℕ):=t-bound z t
def plot(w z t:ℕ)(x:Σ _:ℕ,ℕ):Cell:=
 (x.2,t-2*(bound z t-x.1),bound z t-x.1,rem w z t-x.1-x.2)
theorem tails_mem:(b,c,d,s)∈tails w z t↔b+2*c+3*d+s=w∧d≤z∧c+2*d=t:=by
 rw[tails,mem_filter,sheet_mem]
theorem slices_sum(a w t:ℕ):
  ∑x∈tails w z t,(a+1-prefixDegree x) =
   ∑i∈range (length w z t), ∑j∈range (rem w z t-i+1),(a+1-(j+cut z t+i)):=by
 symm
 rw[sum_sigma']
 refine sum_bij' (fun x _=>plot w z t x) (fun y _=>⟨bound z t-y.2.2.1,y.1⟩)
  ?_ ?_ ?_ ?_ ?_
 · rintro ⟨i,j⟩ hij
   simp only[mem_sigma,mem_range,length,rem] at hij
   rw[plot,tails_mem]
   simp only[rem] at *
   have h₀:=bound_le z t
   have h₁:=bound_mul z t
   clear * - hij h₀ h₁; omega
 · rintro ⟨b,c,d,s⟩ h
   rw[tails_mem] at h
   simp only[mem_sigma,mem_range,length,rem]
   obtain⟨h₀,h₁,h₂⟩:=h
   have h₃:=le_bound h₁ (by omega:2*d≤t)
   clear * - h₀ h₂ h₃; omega
 · rintro ⟨i,j⟩ hij
   simp only[mem_sigma,mem_range,length] at hij
   change (⟨bound z t-(bound z t-i),j⟩:Σ _:ℕ,ℕ)=⟨i,j⟩
   rw[show bound z t-(bound z t-i)=i by clear * - hij; omega]
 · rintro ⟨b,c,d,s⟩ h
   rw[tails_mem] at h
   simp only[plot,rem,Prod.mk.injEq,true_and]
   obtain⟨h₀,h₁,h₂⟩:=h
   have h₃:=le_bound h₁ (by omega:2*d≤t)
   clear * - h₀ h₂ h₃; omega
 · rintro ⟨i,j⟩ hij
   simp only[mem_sigma,mem_range,length] at hij
   change a+1-(j+cut z t+i)=a+1-(j+(t-2*(bound z t-i))+(bound z t-i))
   unfold cut
   have h₁:=bound_mul z t
   clear * - hij h₁; omega
def integrated(z h n:ℤ):=
 6*n*(z+1)*h-3*(z+1+h)*n*(n-1)+n*(n-1)*(2*n-1)
def vol(a w z t:ℕ):=
 (integrated (rem w z t) (2*(a-cut z t:ℕ)+2-(rem w z t:ℤ)) (length w z t)/12).toNat
theorem families(ha:w≤a)(hn:n≤length w z t):
  12*((∑i∈range n,∑j∈range (rem w z t-i+1),(a+1-(j+cut z t+i)):ℕ):ℤ) =
   integrated (rem w z t) (2*(a-cut z t:ℕ)+2-(rem w z t:ℤ)) n:=by
 induction n with
 | zero=>simp[integrated]
 | succ n ih=>
  have hn':=hn
  unfold length at hn'
  have hm:rem w z t+cut z t≤a:=by have hb:=bound_mul z t;unfold rem cut;clear * - ha hn' hb; omega
  have hr:n≤rem w z t:=by unfold rem;clear * - hn'; omega
  have hf:2*∑j∈range (rem w z t-n+1),(a+1-(j+cut z t+n)) =
    (rem w z t-n+1)*(2*(a-cut z t)+2-rem w z t-n):=by
   refine descending fun j hj=> ?_
   clear * - hm hr hj; omega
  have hg:=congrArg (fun y:ℕ=>(y:ℤ)) hf
  simp only[Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,
   Nat.cast_sub hr,Nat.cast_sub (by clear * - hm hr; omega:n≤2*(a-cut z t)+2-rem w z t),
   Nat.cast_sub (by omega:rem w z t≤2*(a-cut z t)+2)] at hg
  rw[sum_range_succ,Nat.cast_add,mul_add,ih (by omega),Nat.cast_succ]
  unfold integrated
  linear_combination 6*hg
theorem volume(ha:w≤a)(t:ℕ):
  ∑x∈tails w z t,(a+1-prefixDegree x)=vol a w z t:=by
 rw[slices_sum,vol,←families ha le_rfl,Int.mul_ediv_cancel_left _ (by decide),Int.toNat_natCast]
def count(a w z b u q t:ℕ):=
 vol a w z t-(if q≤t then vol (a-b) (w-u) (z-1) (t-q) else 0)
theorem count_eq(ha:w≤a)(ht:w-u≤a-b)(q t:ℕ):
  ClipLin.incrementC a w z b u q t=count a w z b u q t:=by
 rw[ClipLin.incrementC,slices,slices,ite_eq_left (Nat.zero_le _),Nat.sub_zero,volume ha,
  volume ht,count]
def plain(a w z t:ℕ):=
 let y:=rem w z t
 let n:=length w z t
 let h:=2*(a-cut z t)+2
 n*(6*(y+1)*(h-y)+(n-1)*(2*n-1)-3*(h+1)*(n-1))/12
theorem plain_eq(ha:w≤a)(t:ℕ):plain a w z t=vol a w z t:=by
 let y:=rem w z t
 let n:=length w z t
 let h:=2*(a-cut z t)+2
 have hz:y≤h:=by unfold h y rem cut bound;clear * - ha; omega
 let L:=6*(y+1)*(h-y)+(n-1)*(2*n-1)
 let R:=3*(h+1)*(n-1)
 have hh:(2:ℤ)*(a-cut z t:ℕ)+2-(y:ℤ)= ↑(h-y):=by unfold h at *;omega
 have he:integrated y (↑(h-y:ℕ)) n=(↑(n*L):ℤ)-↑(n*R):=by
  unfold integrated L R
  by_cases hn:n=0
  · simp[hn]
  simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
   Nat.cast_sub hz,Nat.cast_sub (show 1≤n by omega),
   Nat.cast_sub (show 1≤2*n by omega)]
  ring
 change n*(L-R)/12=(integrated y (2*(a-cut z t:ℕ)+2-(y:ℤ)) n/12).toNat
 rw[hh,he,Nat.mul_sub]
 clear * -; omega
def simple(a w z b u q t:ℕ):=
 plain a w z t-(if q≤t then plain (a-b) (w-u) (z-1) (t-q) else 0)
theorem simple_eq(ha:w≤a)(ht:w-u≤a-b)(q:ℕ):
  simple a w z b u q=count a w z b u q:=by
 funext t
 simp only[simple,count,plain_eq ha,plain_eq ht]
end Aster71.ClipLinRows
end
end
noncomputable section
namespace Aster71.Bevel
variable{ξ χ:ℕ}
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open Census Koala73.Geometry Koala73.Loom
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
variable{bdr:ℕ→ℕ}
variable[Fintype ι][CharP k 2130706433]
theorem extraClipLin(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hZ:Clipped.endWeight H=1)(hQ:topPair H≤r₀)(hp₀:w-Raw.index H≤q₀-r₀)(hS:topSlope H≤L₁)
  (hs:topSlope H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
  (hp:∀P∈shelf k l a w z q₀ L₀,π P∈shelf k l a w z q₀ L₀)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (bal:Savings χ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree L₁ (L₀-L₁) (a-H.totalDegree+(w-Raw.index H)) μ)
  (hφ:principal φ (toE H))
  (hM:Flexible χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ L₀ 1 r₀ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   ClipLin.incrementC a w z H.totalDegree (Raw.index H) (widthLin (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈towerSpace φ pin msg (fun i=>payAt m e ξ (μ i)) H D π l a w
   (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈roofLin φ l a w (t+1)∧y≠0:=by
 have hh':=joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧Clipped.endWeight H≤1∧topPair H≤r₀∧topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ,hS⟩)
 have h₁:=archive_sliding hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
 have hr (t:ℕ):=ClipLin.roof_incrementC hφ (base_ne hh.prime.ne_zero)
  ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
  ((Clipped.base_top H).trans hZ) hM.meter.cap l t
 simp_rw [base_degree,base_index] at hr
 obtain⟨t,hw,y,hy,hs,hn⟩:=sieveC (project_faithful hφ hh) (Or.inl hZ) (Or.inr hp₀) hs store_le
  (ClipLin.roof_startC φ l a w z) (ClipLin.roof_monoC φ l a w z)
  (fun _=>ClipLin.roof_finiteC) (fun t _=>hr t)
  (fun P hP=>ClipLin.project_capC φ (palette_mono le_rfl (fun _ h=>(DoubleCut.caps.mp (caps.mp (stock_le h)).1).1) (store_le hP))) ht h₁
 refine⟨t,hw,y,?_,ClipLin.widen_roof φ hs,hn⟩
 refine Submodule.span_mono (Set.image_mono ?_) hy
 intro P h
 exact⟨store_sub h.1,h.2⟩
end Aster71.Bevel
end
set_option maxHeartbeats 1800000
noncomputable section
namespace Aster71.Swell.Affine.ClipLin
open Aster71.Swell.Affine
open Finset Banner
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z zc χ:ℕ}{xs:List Node}
def lane(χ:ℕ):Scheme:=((if χ%2=1 then 31 else 30,0,false),false)
theorem cropRow(i x:ℕ)(xs:List Node)(a w z b u:ℕ):
  rowSeries (ClipLinRows.simple a w z b u 3) w 5 9 0 i x xs =
  rowSeries (ClipLinRows.simple a w z b u 3) (min w ((w+z)/2)) 5 9 0 i x xs:=by
 rw[rowSeries_eq _ (by decide) (Nat.zero_le _),rowSeries_eq _ (by decide) (Nat.zero_le _)]
 symm
 refine sum_subset (fun t ht=> ?_) ?_
 · simp only[mem_Ico] at ht ⊢
   omega
 intro t ht hn
 simp only[mem_Ico] at ht hn
 have h₀:w+ClipLinRows.bound z t+1-2*t=0:=by have hb:=ClipLinRows.bound_le z t;clear * - ht hn hb; omega
 have hz:ClipLinRows.plain a w z t=0:=by
  simp only[ClipLinRows.plain,ClipLinRows.length,h₀,Nat.min_zero,Nat.zero_mul,Nat.zero_div]
 rw[ClipLinRows.simple,hz,Nat.zero_sub,zero_mul]
def lineChain(χ b u a w l e i x:ℕ):List Node→Bool
 | []=>decide (u*w/(6*radius u)≤ i) &&
   (nodeTest (lane χ) b u a 0 l e i x || nodeTestF (lane χ) b u a 0 l e i x)
 | ⟨j,y⟩ :: xs=>decide (i<j∧x≤y) && pairTest (lane χ) b u a 0 l e i x j y &&
   lineChain χ b u a w l e j y xs
theorem line_march(he:0<e)(hk:k≤u*w/(6*radius u))
  (h:lineChain χ b u a w l e i x xs=true):
  ∃(s:ℕ) (z:ℚ),k≤s∧z<(march k i x xs:ℚ)+1 ∧
   (Offer (lane χ) b u a 0 l e s z∨OfferF (lane χ) b u a 0 l e s z):=by
 induction xs generalizing i x with
 | nil=>
  rw[lineChain,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
  refine⟨i,x,hk.trans h.1,by rw[march];linarith,?_⟩
  exact h.2.imp (node_sound he) (node_soundF he)
 | cons p xs ih=>
  rcases p with ⟨j,y⟩
  rw[lineChain,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain⟨⟨⟨hi,hx⟩,hj⟩,hh⟩:=h
  rw[march]
  split
  next hkj=>
   rw[pairTest,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
   rcases hj with h₀|h₁
   · obtain⟨s,z,hk,hz,ho⟩:=Offer.segment he hi hx hkj (node_sound he h₀.1) (node_sound he h₀.2)
     exact⟨s,z,hk,hz,Or.inl ho⟩
   obtain⟨s,z,hk,hz,ho⟩:=OfferF.segment he hi hx hkj (node_soundF he h₁.1) (node_soundF he h₁.2)
   exact⟨s,z,hk,hz,Or.inr ho⟩
  exact ih hh
def MixedLin(χ b u a w l e t r:ℕ):=
 ∃(k:ℕ) (y:ℚ),3*t<4*(k+1)∧y<r+1∧(Offer (lane χ) b u a w l e k y∨OfferF (lane χ) b u a w l e k y)
def linearPage(χ b u a w l e z i x:ℕ)(xs:List Node):=
 decide (floorCash u≤fuel (lane χ) b u∧b*a<2130706433∧a≤l∧l<18000000 ∧
  0<e∧w≤a∧w-u≤a-b∧LinearPermit b u a w z) && lineChain χ b u z w l e i x xs
theorem linearPage_basic(h:linearPage χ b u a w l e z i x xs=true):
  Basics (lane χ) b u a w l e∧LinearPermit b u a w z∧lineChain χ b u z w l e i x xs=true:=by
 rw[linearPage,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hf,hb,hl,hh,he,ha,ht,hp⟩,hn⟩:=h
 exact⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hp,hn⟩
structure LineCardM(χ b u a w zc l e c:ℕ):Prop extends Basics (lane χ) b u a w l e where
 supply:∃z:ℕ,LinearPermit b u a w z∧ ∃r:ℕ→ℕ,
  (∑t∈range (w+1),Aster71.ClipLin.incrementC a w zc b u 3 t*r t)≤c ∧
   ∀t≤w,MixedLin χ b u z 0 l e t (r t)
theorem lineCardM(h:linearPage χ b 6 a w l e z i x xs=true)
  (hs:rowSeries (ClipLinRows.simple a w zc b 6 3) (min w ((w+zc)/2)) 5 9 0 i x xs≤c):
  LineCardM χ b 6 a w zc l e c:=by
 obtain⟨ha,hp,hc⟩:=linearPage_basic h
 refine⟨ha,z,hp,bdr 5 9 i x xs,?_,?_⟩
 · rw[←cropRow,ClipLinRows.simple_eq ha.large ha.residual,
    rowSeries_eq _ (by decide) (Nat.zero_le _),←range_eq_Ico] at hs
   simp_rw [ClipLinRows.count_eq ha.large ha.residual]
   exact hs
 intro t ht
 have hk:3*t/4≤6*w/(6*radius 6):=by rw[show 6*radius 6=6 by decide];clear * - ht; omega
 obtain⟨s,y,hs,hy,hO⟩:=line_march ha.positive hk hc
 rw[bdr,show 6*radius 5=12 by decide,show 9*t/12=3*t/4 by clear * -; omega]
 exact⟨s,y,by omega,hy,hO⟩
end Aster71.Swell.Affine.ClipLin
end
end
