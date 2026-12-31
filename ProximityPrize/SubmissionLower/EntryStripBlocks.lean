import ProximityPrize.SubmissionLower.EntryPulse
import ProximityPrize.SubmissionLower.EntryMotion
import ProximityPrize.SubmissionLower.Slateord7_3
import ProximityPrize.SubmissionLower.EntryCoupled
import ProximityPrize.SubmissionLower.StationaryFast
import ProximityPrize.SubmissionLower.EntryCurve
import ProximityPrize.SubmissionLower.Arc010
import ProximityPrize.SubmissionLower.EntryStripAccess
import ProximityPrize.SubmissionLower.EntryGate
import ProximityPrize.SubmissionLower.EntryMinorTable
import ProximityPrize.SubmissionLower.EntryStripAccess
import ProximityPrize.SubmissionLower.EntryStripWide
import ProximityPrize.SubmissionLower.EntryStripAccess
import ProximityPrize.SubmissionLower.CommonAux
import ProximityPrize.SubmissionLower.EntryStripDense
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Trace
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
theorem clip_window{a b:ℚ}{m:ℕ}
  (ha:0<a)(ha':a≤2234384)(hm:a≤292*m)
  (hb:40000≤b)(hx:b≤3420*a):
  ∃n c k j:ℕ,2*n≤k*51∧k+j≤81750∧j≤45000∧c≤ m∧c≤n/4 ∧
   (n:ℚ)*a<j*b∧((n:ℚ)*b+1<c*(n:ℚ)^2/3 ∨
    c≤n/100∧(n:ℚ)*b+1<99*c*(n:ℚ)^2/200):=by
 by_cases hhi:900*a≤b
 · refine⟨2025000,min m 20250,79450,2300,by decide,by decide,by decide,
    min_le_left _ _,by omega,?_,?_⟩
   · push_cast;linarith
   right
   refine⟨by omega,?_⟩
   rcases le_total m 20250 with h|h
   · rw[min_eq_left h];push_cast;linarith
   rw[min_eq_right h];push_cast;linarith
 let t:=min 210000 ⌊11000*b/a⌋₊
 have ht:t≤210000:=min_le_left _ _
 have hta:(t:ℚ)*a≤11000*b:=
  (le_div_iff₀ ha).mp ((Nat.cast_le.mpr (min_le_right _ _)).trans
   (Nat.floor_le (by have:0<b:=(by linarith);positivity)))
 have hlo:190≤(t:ℚ):=by
  have hh:(190:ℚ)≤11000*b/a:=(le_div_iff₀ ha).mpr (by linarith)
  exact_mod_cast (le_min (by decide:190≤210000) (Nat.le_floor hh))
 have hm':3*b+3<4*(t:ℚ)*m∧3*b+3<4*(t:ℚ)*t:=by
  have hx:=mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℚ) t)
  rcases le_total 210000 ⌊11000*b/a⌋₊ with hh|hh
  · have he:(t:ℚ)=210000:=by rw[show t=210000 from min_eq_left hh];norm_num
    rw[he] at hx ⊢
    constructor<;>linarith
  have hh':=(div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (11000*b/a))
  rw[show ⌊11000*b/a⌋₊ = t from (min_eq_right hh).symm] at hh'
  have hta':=mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg (α:=ℚ) t)
  have ht':=mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℚ) t)
  constructor<;>linarith
 refine⟨4*t,min m t,34200,45000,?_,by omega,by decide,min_le_left _ _,by omega,?_,?_⟩
 · omega
 · push_cast;linarith
 left
 have hc:3*b+3<4*(t:ℚ)*(min m t:ℕ):=by
  rcases le_total m t with h|h
  · rw[min_eq_left h];exact hm'.1
  rw[min_eq_right h];exact hm'.2
 rw[Nat.cast_mul,Nat.cast_ofNat]
 linarith only[hlo,mul_lt_mul_of_pos_left hc (show(0:ℚ)<t by linarith)]


theorem clip_degree_budget:75334*291≤(81750-75334)*3420:=Dp



end Aster71.Trace
noncomputable section
namespace Aster71.Trace
set_option linter.all false
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P I:Ideal (MvPolynomial Coord E)}
 {R H:MvPolynomial Coord E}{s l:ℕ}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
 {B:Box Coord}{j:K→ Coord→E}{T:Finset K}
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
theorem tangent_clip[CharP E 2130706433][Infinite E](h:Trace B P T j l s 51 81750)
  (hc:Controlled B D T j s 51)(hi:I.IsPrime)(hd:dim I=2)
  (hip:I≤P)(ht:Tangent D I)(hr:Prime R)(hm:R∈I)
  (hr':pderiv 3 R≠0)(h₀:R.totalDegree≤292)
  (hh:H∈I)(hh':pderiv 3 H∉I)
  (ha:affineDegree I≤2234384)
  (hz:40000≤affineDegree P)(hx:affineDegree P≤3420*affineDegree I)
  (hs:51≤ s):Tangent D P:=by
 have he:=Projection.base_dim hi hd hh hh'
 have hb:(Projection.base I).IsPrime:=Ideal.comap_isPrime _ _
 obtain⟨p,hp,hp'⟩:=Projection.prime_surface hb he
 have hp₀:Projection.lower E p∈I:=by
  change p∈Projection.base I
  rw[hp'];exact Ideal.mem_span_singleton_self _
 have hp₁:Projection.lower E p≠0:=
  (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr hp.ne_zero
 have hbound:affineDegree I≤292*p.totalDegree:=by
  apply(sweep_joint_degree hd hr hm (Projection.independent hp₁ (Projection.lower_degree3 _) hr') hp₀).trans
  exact mul_le_mul (by exact_mod_cast h₀) (Nat.cast_le.mpr (totalDegree_rename_le _ _))
   (by positivity) (by norm_num)
 obtain⟨n,c,k,j₁,hn,hkj,hj,hm',hn',ht',hspace⟩:=
  clip_window (affineDegree_pos hi.ne_top) ha hbound hz hx
 have hne:T.Nonempty:=by
  by_contra hh
  rw[not_nonempty_iff_eq_empty] at hh
  apply h.excess
  exact load_unit h.dim_eq (by rw[hh,card_empty,Nat.cast_zero];positivity)
 obtain⟨z,hz⟩:=hne
 have hsmall:=curve_section_bound h.prime h.dim_eq (h.sites z hz) n
 have hlarge:(n:ℚ)*affineDegree P+1 <
   (affineHilbertFunction (Ideal.span {p}) n:ℚ):=by
  rcases hspace with h₀|⟨hd₀,h₀⟩
  · exact h₀.trans_le (section_min hp.ne_zero (Nat.cast_le.mpr hm') hn')
  exact h₀.trans_le (section_tight hp.ne_zero (Nat.cast_le.mpr hm') hd₀)
 rw[affineDegree,show(affineHilbertPolynomial P).natDegree=1 from h.dim_eq] at hlarge
 norm_num[Nat.factorial] at hlarge
 rw[←hp'] at hlarge
 have hrank:=((Nat.cast_le.mpr (Projection.base_bound P n):
   (affineHilbertFunction (Projection.base P) n:ℚ)≤affineHilbertFunction P n).trans
   hsmall).trans_lt hlarge
 have hsub:Projection.base I≤Projection.base P:=fun _ hg=>hip hg
 obtain⟨g,hg,hg',hdg⟩:=shrink_section hsub (Nat.cast_lt.mp hrank)
 let L:=Projection.lower E g
 have hdg':L.totalDegree≤n:=(totalDegree_rename_le _ _).trans hdg
 have hcost:Tariff B s 51 L k:=by
  have hk:2*n≤k*s:=hn.trans (Nat.mul_le_mul_left k hs)
  have hk':2*n≤k*51:=hn
  constructor
  · rw[h.speeds.first]
    exact WeightCap.of_total (by omega)
  rw[h.speeds.second]
  have hcap:WeightCap (fun i:Fin 3=>i.val) (g.totalDegree*2) g:=
   weight_ordinary (k:=2) (fun i:Fin 3=>show i.val≤2 by omega) g
  apply(hcap.mono (show g.totalDegree*2≤k*51 by omega)).substitute (Projection.lower E).toRingHom
  · intro x
    change WeightCap Fin.val 0 (rename Fin.castSucc (C (σ:=Fin 3) x))
    rw[rename_C];exact WeightCap.const _
  intro i
  change WeightCap Fin.val i.val (rename Fin.castSucc (MvPolynomial.X (R:=E) i))
  rw[rename_X];exact WeightCap.var _
 have hc':Still D P j₁ L:=h.still hcost (t:=1) Dp (by omega)
  (fun z hz=>thick_one.mpr (h.sites z hz L hg)) hc.samples hc.deriv
 apply trace_tangent hi hd hip h.prime h.dim_eq ht (show L∉I from hg') hc' (by omega)
 exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdg')
  (affineDegree_pos hi.ne_top).le) ht'

end Aster71.Trace
end
noncomputable section
namespace Aster71
set_option linter.all false
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
open Trace in
theorem Trace.clip_long[CharP E 2130706433](h:Trace B₀ D T j₀ l 291 51 81750)
  {i:Coord}(hjet:JetData f ι u d j₀ T i n)(h₀:M.value=0)
  (hreg:∀z∈T,M.Regular d (j₀ z))
  (h₁:M.Small B₀.S 291)(h₂:M.Small B₀.T 51)
  (hr:r.Valid b.d)(hn:2*r.x≤n)(hmax:r.surface≤75334)
  (hl:l≤49584)
  (hp:G.IsPrime)(hd:dim G=2)(hgd:affineDegree G≤2234384)(hle:G≤D)
  (ht:Tangent (M.differential d) G)
  (hU:Prime U)(hU':U∈G)(hU'':pderiv 3 U≠0)(hdeg:U.totalDegree≤292)
  (hR:R∈G)(hR':pderiv 3 R∉G)
  (hcheck:M.mid_check d b ι u n r.x∉G):
  M.mid_check d b ι u n r.x∈D ∧
   Tangent (M.differential d) D:=by
 have hs:51≤291:=by decide
 have hv:25≤51:=by decide
 have hs':=Trace.clip_degree_budget
 let H:=M.mid_check d b ι u n r.x
 obtain⟨hb,hx,hx',_⟩:=hr.bounds
 have h':b.d≤r.x:=by omega
 have hfee:Tariff B₀ 291 51 H (r.wt b.d):=
  ⟨h₁.mid_check _ _ _ _ h' hn,h₂.mid_check _ _ _ _ h' hn⟩
 have hc:=Motion.controlled h₁ h₂ hreg
 have hc':=hr.charges.1
 generalize hδ:(18830:ℕ)=δ at hc' hb
 let t:=r.x-δ
 have ht':0<t:=by unfold t;omega

 have hlen:(81750-75334)*t<2130706433:=by
  have ht₀:t≤37233:=by unfold t;omega
  exact lt_of_le_of_lt (Nat.mul_le_mul (show 81750-75334≤17000 by omega) ht₀) Dp
 have hw:r.wt b.d≤75334*t:=
  hc'.le.trans (Nat.mul_le_mul_right t hmax)
 have hstill:Still (M.differential d) D ((81750-75334)*t) H:=
  h.still hfee ht' (by
   have he:75334*t+(81750-75334)*t=t*81750:=by
    rw[←Nat.add_mul,Nat.add_sub_of_le (show 75334≤81750 by omega),Nat.mul_comm]
   rw[←he]
   exact Nat.add_le_add_right hw _) (hjet.mid_check hreg h₀ b hδ (by omega) hn)
   (fun z hz=>Tangent.thickened (hreg z hz).velocity _) hc.deriv
 have htotal:0<(81750-75334)*t:=Nat.mul_pos (by omega) ht'
 refine⟨by simpa using hstill 0 htotal,?_⟩
 by_cases hz:affineDegree D≤40000
 · exact h.tangent_lower hc hz (hv.trans hs) hv (by omega) (by omega) hjet.values
 by_cases hmid:affineDegree D≤(3420:ℚ)*affineDegree G
 · exact h.tangent_clip hc hp hd hle ht hU hU' hU'' hdeg hR hR' hgd
    (le_of_not_ge hz) hmid hs
 refine trace_tangent hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
 have hcost:H.totalDegree≤(81750-75334)*t*3420:=by
  have hh:=hfee.first
  rw[h.speeds.first] at hh
  exact(total_of_cap hh).trans ((Nat.mul_le_mul_right 291 hw).trans (by
   have hbudget:=Nat.mul_le_mul_right t hs'
   rw[Nat.mul_right_comm 75334 291,Nat.mul_right_comm (81750-75334) (3420)] at hbudget
   exact hbudget))
 calc
  _≤(((81750-75334)*t*3420:ℕ):ℚ)*affineDegree G:=
   mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcost) (affineDegree_nonneg _)
  _=(((81750-75334)*t:ℕ):ℚ)*((3420:ℚ)*affineDegree G):=by push_cast;ring
  _<_:=mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by exact_mod_cast htotal)


end Aster71
end
noncomputable section
namespace Aster71.Shadow
set_option linter.all false
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{P J:Ideal (MvPolynomial Coord E)}
 {R F G Q:MvPolynomial Coord E}{B:Box Coord}
 {d:Derivation ℤ E E}{b w l:ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
end Aster71.Shadow
end
noncomputable section
namespace Aster71
set_option linter.all false
section
open Polynomial Finset Koala73.Geometry Koala73.Protocol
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
end
section
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{s y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}{v₀:ℕ}
 [Infinite E]
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
end
end Aster71
end
namespace Aster71.Trace
set_option linter.all false
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
end Aster71.Trace
noncomputable section
namespace Aster71
set_option linter.all false
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
end Aster71
end
namespace Aster71.Trace
set_option linter.all false
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
end Aster71.Trace
noncomputable section
namespace Aster71
section
set_option linter.all false
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
section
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
variable{b₀ w₀ w₁:ℕ}
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
section
end
section
end
end
section
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n l:ℕ}{H:MvPolynomial Coord E}
 {f:Family}{ι:K →+* E}{u:E}{j₀:K→ Coord→E}
 {T:Finset K}{B₀:Box Coord}{r:MidRate}{b:f.MidBasis}
set_option maxHeartbeats 1450000
set_option maxRecDepth 18000
/-- A short equation on the samples need not be the equation defining the
ambient variety. A component off the equation is bounded by cutting once.
On a component in the equation, use the last variable locally. -/
theorem JetData.clip_small_curve[CharP E 2130706433]
  (hjet:JetData f ι u d j₀ T 3 n)(he:Speeds B₀ l 291 51)
  (hr:r.Valid b.d)(hn:2*r.beta≤n)(hl:l≤r.c)
  (hH:H≠0)(ha:H.totalDegree≤146)(hw:WeightCap Fin.val 25 H)
  (hv:∀z∈T,eval (j₀ z) H=0):
  RateCap (B₀.chart E) ⊥ T j₀ (fun _=>1) 1 ((r.c+1:ℚ)/l):=by
 intro P _ hp hd
 by_cases hh:H∈P
 · let i:=H.vars.max' (has_variable hp.ne_top hh hH)
   have hi:i∈H.vars:=max'_mem _ _
   have hq:Law H i 146 25:=⟨ha,hw,fun _ hz=>le_max' _ _ hz⟩
   have hj:=hjet.sub (show T⊆T from fun _ hz=>hz) (show i≤3 by omega)
   exact hj.mid_curve hq hi (by decide:146<2130706433) he Dp
    (by omega) hr hn hl P ((Ideal.span_singleton_le_iff_mem _).mpr hh) hp hd
 have hallow:Allowed (B₀.chart E) H (1/(l:ℚ)):=by
  have hpos:=he.pos
  refine⟨l,1,hpos,B₀.power (a:=291) (b:=51) ?_ ?_ he.horizontal he.vertical,?_⟩
  · rw[he.first,one_mul]
    exact(WeightCap.of_total ha).mono Dp
  · rw[he.second,one_mul]
    exact hw.mono Dp
  rw[Nat.cast_one,mul_one_div,div_self (by positivity)]
 have hcut:=curve_cut (v:=fun _=>1) hjet.inj hp hd hh hallow (fun z hz=>by
  apply Ideal.mem_sup_right
  rw[thick_one,aeval_eq_eval]
  exact hv z hz)
 refine cap_mono hcut (fun _=>le_rfl) (mul_le_mul_of_nonneg_right ?_ (coeff_nonneg hd.le))
 exact div_le_div_of_nonneg_right (by linarith [show(0:ℚ)≤r.c by positivity]:(1:ℚ)≤r.c+1) (by positivity)

end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol Contact.JointSeed
open scoped Classical
local notation "Coord" => Fin 4
variable{E:Type} [Field E]{d:Derivation ℤ E E}
 {n l w:ℕ}{H Q:MvPolynomial Coord E}{i:Coord}
 {f:Family}{ι:K →+* E}{u:E}{j:K→ Coord→E}
 {T:Finset K}{B:Box Coord}{r:MidRate}{b:f.MidBasis}
set_option maxHeartbeats 1550000
set_option maxRecDepth 19000
/-- Prolong an equation from an earlier jet through the third jet. The last
prolongation is linear in the new variable, preserving the rate exactly. -/
theorem JetData.clip_linear_law(hj:JetData f ι u d j T 3 n)
  (hQ:Law Q i 292 w)(hi:i<3)(hw:w-i.val≤50)
  (hv:∀z∈T,eval (j z) Q=0):
  ∃F:MvPolynomial Coord E,F.totalDegree≤292∧WeightCap Fin.val 53 F ∧
   pderiv 3 F=pderiv i Q∧pderiv 3 (pderiv 3 F)=0 ∧
   ∀z∈T,eval (j z) F=0:=by
 generalize he:3-i.val=k
 induction k using Nat.strong_induction_on generalizing i w Q with
 | ind k ih=>
  let a:Coord:=⟨i.val+1,by omega⟩
  have ha:i.val+1=a.val:=rfl
  let F:=dr d 1 (after a) Q
  have hF:Law F a 292 (w+1):=hQ.next (follows ha)
  have hF':pderiv a F=pderiv i Q:=prolong_pd d hQ.upper ha
  have hz (z:K) (hz:z∈T):eval (j z) F=0:=
   prolong_value hQ.upper (follows ha) ((hj.aligned z hz).sub (by omega)) (hv z hz)
  by_cases e:a=3
  · rw[e] at hF'
    exact⟨F,hF.ordinary,hF.index.mono (by omega),hF',
     by rw[hF'];exact(active_pd (j:=i) hQ.upper).silent hi,hz⟩
  obtain⟨G,hg,hw',hs,hs',hv'⟩:=
   ih (3-a.val) (by omega) hF (by omega) (by omega) hz rfl
  exact⟨G,hg,hw',hs.trans hF',hs',hv'⟩


end
section
set_option linter.all false
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
section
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
variable{b₀ w₀ w₁:ℕ}
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
end
section
open Contact.JointSeed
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
 {M:Motion E Coord}{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}{y t:ℕ}
variable{A B:Polynomial H}{χ:K →+* H}{z w:H}
variable{r:MidRate}{W:Coord→ℕ}{l:ℕ}
variable{D G:Ideal (MvPolynomial Coord E)}{R S:MvPolynomial Coord E}
 {κ₀:K →+* k}{a e:ℚ}
variable{T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}
 [Infinite E]
variable{U V:MvPolynomial Coord E}
variable{L:MvPolynomial Coord E}
variable{b₀ w₀ w₁:ℕ}
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
end
end
end Aster71
end
noncomputable section
namespace Aster71.Layers
section
set_option linter.all false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Aster71.Tests Aster71.Contact Aster71.Contact.JointSeed
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H D Q:MvPolynomial Coord E}{b u m:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}
 {d:Derivation ℤ E E}{U:K→E}{B:Box Coord}{l:ℕ}
set_option maxHeartbeats 2500000
set_option maxRecDepth 19000
def ClipMove(U:K→E)(y:K→ Coord→E)(T:Finset K)
  (D:MvPolynomial Coord E):Prop:=
 D∈flat.frame E 291 50 ∧
 ∃A∈flat.frame E 292 54, ∃B∈flat.frame E 291 51,
  ∀z∈T,eval (y z) A=eval (y z) D*U z ∧
   eval (y z) B=eval (y z) (pderiv 3 D)*U z

def clipAt(U:K→E)(y:K→ Coord→E)(T:Finset K)(z:K):Prop:=
 ∃D,ClipMove U y T D∧eval (y z) D≠0

/-- On each component we may use a low equation or one motion which is
regular at some incident point. It may be singular at all the other points. -/
def ClipMobile(U:K→E)(y:K→ Coord→E)(T:Finset K):Prop:=
 ∀S⊆T,
  (∃Q:MvPolynomial Coord E,Q≠0∧Q.totalDegree≤146∧WeightCap Fin.val 25 Q ∧
   ∀z∈S,eval (y z) Q=0) ∨
  (∃Q:MvPolynomial Coord E,Q≠0∧Q.totalDegree≤292∧WeightCap Fin.val 50 Q ∧
   3∉Q.vars∧ ∀z∈S,eval (y z) Q=0) ∨
  (∃z∈S,clipAt U y S z)

theorem ClipMobile.sub(h:ClipMobile U y T)(hs:S⊆T):ClipMobile U y S:=
 fun S' hs'=>h S' (hs'.trans hs)

theorem ClipMobile.layer(h:ClipMove U y T D)
  (ht:ClipMobile U y (T.filter (fun z=>eval (y z) D=0))):ClipMobile U y T:=by
 intro S hs
 by_cases hn:∀z∈S,eval (y z) D=0
 · exact ht S (fun z hz=>mem_filter.mpr ⟨hs hz,hn z hz⟩)
 push_neg at hn
 obtain⟨z,hz,he⟩:=hn
 obtain⟨hd,A,ha,B,hb,hab⟩:=h
 exact Or.inr (Or.inr ⟨z,hz,D,⟨hd,A,ha,B,hb,fun i hi=>hab i (hs hi)⟩,he⟩)

theorem ClipMobile.terminal(h:ClipMove U y T D)(hn:D≠0)(hd:3∉D.vars):
  ClipMobile U y T:=by
 apply ClipMobile.layer h
 intro S hs
 have hb:=(flat_mem.mp h.1).1
 have hw:=(flat.mem_frame.mp h.1).2
 rw[flat_standard.second] at hw
 exact Or.inr (Or.inl ⟨D,hn,hb.trans Dp,hw,hd,fun z hz=>(mem_filter.mp (hs hz)).2⟩)

theorem ClipMove.allowed(h:ClipMove U y T D)(he:Speeds B l 291 51):
  Allowed (B.chart E) D (1/(l:ℚ)):=by
 have hd:=h.1
 rw[flat.mem_frame,flat_standard.first,flat_standard.second] at hd
 have hp:=he.pos
 refine⟨l,1,hp,B.power (a:=291) (b:=51) ?_ ?_ he.horizontal he.vertical,?_⟩
 · rw[he.first,one_mul]
   exact hd.1
 · rw[he.second,one_mul]
   exact hd.2.mono Dp
 rw[Nat.cast_one,mul_one_div,div_self (by positivity)]

variable[CharP E 2130706433]

theorem ClipMove.regular(h:ClipMove (fun z=>d (y z 3)) y T D)
  (hj:∀z∈T,Aligned d (y z) 3):
  ∃M:Motion E Coord,M.value=0∧M.Small (fun _=>1) 291∧M.Small Fin.val 51 ∧
   ∀z∈T.filter (fun i=>eval (y i) D≠0),M.Regular d (y z):=by
 obtain⟨hd,A,hA,B,hB,he⟩:=h
 rw[flat.mem_frame,flat_standard.first,flat_standard.second] at hd hA hB
 let c:=(24:E)⁻¹
 have hc:(24:E)*c=1:=by
  have hp:(24:E)≠0:=by
   simpa using (show((24:ℕ):E)≠0 by
    rw[Ne,CharP.cast_eq_zero_iff E 2130706433]
    decide)
  exact mul_inv_cancel₀ hp
 refine⟨Coupled.run d (MvPolynomial.C c*A) D (MvPolynomial.C c*B),rfl,?_,?_,?_⟩
 · exact Coupled.small d (a:=291) (b:=291) hd.1 (hA.1.scal c) (hB.1.scal c)
    le_rfl le_rfl Dp (after_one 3)
 · exact Coupled.small d (a:=50) (b:=51) hd.2 (hA.2.scal c) (hB.2.scal c)
    Dp le_rfl Dp (after_index 3)
 intro z hz
 obtain⟨hz,hn⟩:=mem_filter.mp hz
 refine Coupled.regular (hj z hz) hn ?_ ?_
 · rw[eval_mul,eval_C,←mul_assoc,hc,one_mul]
   exact(he z hz).1
 rw[eval_mul,eval_C,←mul_assoc,hc,one_mul]
 exact(he z hz).2


theorem ClipMobile.affine(hd:Q.totalDegree≤292)(hw:WeightCap Fin.val 53 Q)
  (hi:3∈Q.vars)(h₀:pderiv 3 (pderiv 3 Q)=0)
  (hj:∀z∈T,Aligned d (y z) 3)(hv:∀z∈T,eval (y z) Q=0):
  ClipMobile (fun z=>d (y z 3)) y T:=by
 have hm:ClipMove (fun z=>d (y z 3)) y T (pderiv 3 Q):=by
  refine⟨?_, -dr d 1 (after 3) Q, ?_,0,Submodule.zero_mem _, ?_⟩
  · rw[flat.mem_frame,flat_standard.first,flat_standard.second]
    exact⟨(WeightCap.of_total hd).pd 3,hw.pd 3⟩
  · rw[flat.mem_frame,flat_standard.first,flat_standard.second]
    exact⟨(dr_cap d 1 (after 3) WeightCap.one (after_one 3) (WeightCap.of_total hd)).neg,
     (dr_cap d 1 (after 3) (WeightCap.one.mono (by decide:0≤1)) (after_index 3) hw).neg⟩
  intro z hz
  have hsub (i:Coord) (hi':i≠3):eval (y z) (after 3 i)=d (y z i):=by
   have hh:=(hj z hz).trimmed i hi'
   rw[freeze_full] at hh
   exact hh
  have hc:=Implicit.correction d (after 3) Q 3 (y z) hsub (hv z hz)
  have hzero:eval (y z) (after 3 3)=0:=by simp[after]
  simp only[map_neg,hc,hzero,h₀,map_zero,zero_mul,and_true]
  ring
 have hn:pderiv 3 Q≠0:=active_partial
  (hd.trans_lt (by decide:292<2130706433)) hi
 refine ClipMobile.terminal hm hn (fun hv=> ?_)
 have hh:=(flat_mem.mp hm.1).1
 exact active_partial (hh.trans_lt (by decide:291<2130706433)) hv h₀

end
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Aster71.Tests Aster71.Contact Aster71.Contact.JointSeed
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E]
 {Q:MvPolynomial Coord E}{T S:Finset K}{y:K→ Coord→E}
 {d:Derivation ℤ E E}{U:K→E}
set_option maxHeartbeats 1800000
set_option maxRecDepth 17000
structure ClipRigid(d:Derivation ℤ E E) (y:K→ Coord→E) (S:Finset K):Prop where
 small:∀Q:MvPolynomial Coord E,Q.totalDegree≤146→ WeightCap Fin.val 28 Q →
  (∀z∈S,eval (y z) Q=0)→Q=0
 plane:∀Q:MvPolynomial Coord E,Q.totalDegree≤292→ WeightCap Fin.val 50 Q →
  3∉Q.vars→(∀z∈S,eval (y z) Q=0)→Q=0
 affine:∀Q:MvPolynomial Coord E,Q.totalDegree≤292→ WeightCap Fin.val 53 Q →
  3∈Q.vars→(∀z∈S,eval (y z) Q=0)→pderiv 3 (pderiv 3 Q)≠0
 fixed:∀z∈S, ¬ clipAt (fun i=>d (y i 3)) y S z


theorem ClipMove.square(hd:Q.totalDegree≤146)(hw:WeightCap Fin.val 28 Q)
  (hj:∀z∈T,Aligned d (y z) 3)(hv:∀z∈T,eval (y z) Q=0):
  ClipMove (fun z=>d (y z 3)) y T (pderiv 3 Q*pderiv 3 Q):=by
 let B:= -dr d 1 (after 3) Q
 have h₀:=WeightCap.of_total hd
 have h₁:WeightCap (fun _=>1) 146 B:=
  (dr_cap d 1 (after 3) WeightCap.one (after_one 3) h₀).neg
 have h₂:WeightCap Fin.val 29 B:=
  (dr_cap d 1 (after 3) (WeightCap.one.mono (by decide:0≤1)) (after_index 3) hw).neg
 let P:=B*pderiv 3 (pderiv 3 Q)
 have hp₁:WeightCap (fun _=>1) 291 P:=
  (h₁.mul ((h₀.pd 3).pd 3)).mono Dp
 have hp₂:WeightCap Fin.val 51 P:=
  (h₂.mul ((hw.pd 3).pd 3)).mono Dp
 refine⟨?_,B*pderiv 3 Q,?_,P+P,?_,?_⟩
 · rw[flat.mem_frame,flat_standard.first,flat_standard.second]
   exact⟨((h₀.pd 3).mul (h₀.pd 3)).mono Dp,((hw.pd 3).mul (hw.pd 3)).mono Dp⟩
 · rw[flat.mem_frame,flat_standard.first,flat_standard.second]
   exact⟨(h₁.mul (h₀.pd 3)).mono Dp,(h₂.mul (hw.pd 3)).mono Dp⟩
 · rw[flat.mem_frame,flat_standard.first,flat_standard.second]
   exact⟨hp₁.add hp₁,hp₂.add hp₂⟩
 intro z hz
 have hsub (i:Coord) (hi':i≠3):eval (y z) (after 3 i)=d (y z i):=by
  have hh:=(hj z hz).trimmed i hi'
  rw[freeze_full] at hh
  exact hh
 have hc:=Implicit.correction d (after 3) Q 3 (y z) hsub (hv z hz)
 have hzero:eval (y z) (after 3 3)=0:=by simp[after]
 simp only[P,B,pderiv_mul,eval_add,eval_mul,map_neg,hc,hzero]
 constructor<;>ring

variable[CharP E 2130706433]

theorem ClipMobile.square(hn:Q≠0)(hd:Q.totalDegree≤146)
  (hw:WeightCap Fin.val 28 Q)
  (hj:∀z∈T,Aligned d (y z) 3)(hv:∀z∈T,eval (y z) Q=0):
  ClipMobile (fun z=>d (y z 3)) y T:=by
 by_cases hi:3∈Q.vars
 · have hne:=active_partial (hd.trans_lt (by decide:146<2130706433)) hi
   have hb:=partial_degree _ hne
   apply ClipMobile.layer (ClipMove.square hd hw hj hv)
   intro S hs
   refine Or.inl ⟨_,hne,by omega,hw.pd 3,?_⟩
   intro z hz
   have hm:=(mem_filter.mp (hs hz)).2
   rw[eval_mul] at hm
   exact(mul_self_eq_zero.mp hm)
 intro S hs
 exact Or.inr (Or.inl ⟨Q,hn,hd.trans Dp,hw.mono Dp,hi,
  fun i h=>hv i (hs h)⟩)


end
end Aster71.Layers
end
noncomputable section
namespace Aster71
set_option linter.all false
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol Layers
open scoped Classical Pointwise
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
  {n m i j:ℕ}
variable{k:Type} [Field k][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{d:Derivation ℤ E E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "Coord" => Fin 4
variable{f:Family}{b:f.MidBasis}{ι:K →+* E}{u:E}
 {r:MidRate}{l:ℕ}{κ₀:K →+* k}
 {T:Finset K}{j₀:K→ Coord→E}{B₀:Box Coord}
 {U V:MvPolynomial Coord E}{b₀ w₀ w₁:ℕ}
set_option maxHeartbeats 2700000
set_option maxRecDepth 24000
/-- A prime component on which all local motions vanish. In the surface
case every curve still satisfies its bound, so Heavy.contains applies. -/
structure ClipBottleneck(H:MvPolynomial Coord E) (d:Derivation ℤ E E)
  (T:Finset K)(y:K→ Coord→E)(B:Box Coord)(l c:ℕ)
  (P:Ideal (MvPolynomial Coord E)):Prop where
 contains:H∈P
 prime:P.IsPrime
 rigid:ClipRigid d y (incident P T y)
 charge:
  (dim P=1∧ ¬ Cap (load P T y (fun _=>1)) 1 (((c+1:ℚ)/l)*coeff (B.chart E) P 1)) ∨
  (Heavy B P (incident P T y) y 291 51 l ((c+1:ℚ)/l) 49000 ∧
   ¬ Cap (load P T y (fun _=>1)) 2 ((6172000000/(l:ℚ)^2)*coeff (B.chart E) P 2))





end Aster71
end
noncomputable section
namespace Aster71.Layers
set_option linter.all false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
section
variable{s:ℚ}{l:ℕ}
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
def ClipvRate(_:ℕ):=51
def ClipsRate(_ _:ℕ):=291

def ClipcostH(b u:ℕ)(s:ℚ):ℚ:=
 let v:ℚ:=ClipvRate u
 ((6*b-11*u)*20*v+18*u*s)*v^2

def ClipcostM(b u:ℕ)(s:ℚ)(a w:ℕ):ℚ:=
 let v:ℚ:=ClipvRate u
 v*(20*v*(6*u*a+6*w*b-11*u*w)+12*u*w*s)

structure ClipGauge(B:Box Coord) (b u l:ℕ) (s:ℚ):Prop extends Room B where
 speed:Speeds B l (ClipsRate b u) (ClipvRate u)
 scale:l≤49584
 multiple:3∣l
 hor:(B.a:ℚ)*20=l*s
 vert:B.b=l*ClipvRate u
 low:3≤u
 high:b≤292

namespace ClipGauge
variable(h:ClipGauge B b u l s)
include h

theorem volume_eq:strength B l b u=ClipcostH b u s:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.speed.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold strength Census.volume ClipcostH
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring

theorem mixed_eq(a w:ℕ):charge B l b u a w=ClipcostM b u s a w:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr h.speed.pos
 have he:(B.a:ℚ)=l*s/20:=by linarith only[h.hor]
 unfold charge mixed ClipcostM
 rw[he,h.vert,Nat.cast_mul]
 field_simp
 ring

end ClipGauge

theorem Clipgauge{j:ℕ}(hu:3≤u)(hb:b≤292)
  (hv:33*(ClipvRate u:ℚ)≤ s)(hs:5820≤ s)
  (hl:1≤l)(hl':l≤292)(he:l*s=j):
  ∃B:Box Coord,∃l,ClipGauge B b u l s:=by
 have h₁:33*(l*ClipvRate u)≤j:=by
  have hh:=mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg l)
  exact_mod_cast (show 33*((l:ℚ)*ClipvRate u)≤(j:ℚ) by linarith only[hh,he])
 have h₂:5820*l≤j:=by
  have hh:=mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg l)
  exact_mod_cast (show 5820*(l:ℚ)≤(j:ℚ) by linarith only[hh,he])
 have hv':0<ClipvRate u:=by unfold ClipvRate;omega
 have hp:0<l*ClipvRate u:=by positivity
 have hm:120*l*ClipvRate u<6*j:=by rw[mul_assoc];omega
 have hn:6*(20*l*ClipvRate u)=120*l*ClipvRate u:=by ring
 have hd:6*(20*l*ClipvRate u)≤6*j:=hn.le.trans hm.le
 have hq:120*l*ClipsRate b u≤6*j:=by
  unfold ClipsRate
  omega
 have h₀:=standard (show 0<20*l*ClipvRate u by positivity) hd
 refine⟨scalarBox _ _ (by positivity) hd,120*l,
  ⟨h₀,hn.trans_lt hm,dvd_mul_right ..⟩,
  ⟨h₀.first,h₀.second,by positivity,by unfold ClipsRate;omega,hv',hq,hn.ge⟩,
  by omega,by omega,?_,hn,hu,hb⟩
 change ((6*j:ℕ):ℚ)*20=((120*l:ℕ):ℚ)*s
 push_cast
 linarith only[he]
variable{v:ℕ}{p₀ q₀ s₁ s₂ h k h₁ h₂ k₁ k₂:ℚ}
variable(hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
 (hb:(b:ℚ)=p₀*l+q₀*v)(he:s=p₀*s₁+q₀*s₂)

include hs hb he


theorem ClipcostH_blend(u:ℕ):
  ClipcostH b u s=p₀*ClipcostH l u s₁+q₀*ClipcostH v u s₂:=by
 unfold ClipcostH
 rw[hb,he]
 linear_combination -220*(u:ℚ)*(ClipvRate u:ℚ)^3*hs.symm

theorem ClipcostM_blend(u a w:ℕ):
  ClipcostM b u s a w=p₀*ClipcostM l u s₁ a w+q₀*ClipcostM v u s₂ a w:=by
 unfold ClipcostM
 rw[hb,he]
 linear_combination 20*(ClipvRate u:ℚ)^2*(6*(u:ℚ)*a-11*(u:ℚ)*w)*hs.symm

theorem Clipself_blend(u:ℕ):
  ClipcostM b u s b u=p₀*ClipcostM l u s₁ l u+q₀*ClipcostM v u s₂ v u:=by
 unfold ClipcostM
 rw[hb,he]
 linear_combination -220*(u:ℚ)^2*(ClipvRate u:ℚ)^2*hs.symm

theorem Clipcenter_blend(u a w r t z:ℕ)(ε:ℚ):
  ClipcostM b u s (a+3) (w+3)+ε+z*ClipcostM b u s r t =
   p₀*(ClipcostM l u s₁ (a+3) (w+3)+ε+z*ClipcostM l u s₁ r t)+
   q₀*(ClipcostM v u s₂ (a+3) (w+3)+ε+z*ClipcostM v u s₂ r t):=by
 rw[ClipcostM_blend hs hb he,ClipcostM_blend hs hb he]
 linear_combination ε*hs.symm

end
section
variable{p₀ q₀ s s₁ s₂ κ ε τ f σ:ℚ}{l v:ℕ}
variable{L₀:ℕ}
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
structure ClipGate(a w b u r t z n m L₀:ℕ) (s f κ ε τ σ:ℚ):Prop where
 first:33*(ClipvRate u:ℚ)≤ s
 second:5820≤ s
 pos:0<ClipcostH b u s
 cap:ClipcostM b u s b u≤κ
 horizontal:((a+3:ℕ):ℚ)*20≤τ*s
 vertical:((w+3:ℕ):ℚ)≤τ*ClipvRate u
 margin:117768*ClipcostM b u s (a+3) (w+3)*τ*min (density f n+κ/2) (2*density f n+κ/6)≤ε^2*f
 valid:Valid (ClipcostH b u s) (ClipcostM b u s b u) (ClipcostM b u s r t)
  (ClipcostM b u s (a+3) (w+3)+ε+z*ClipcostM b u s r t) (density f n)
  (depthBound a r z L₀) m (occupancy a w b u r t z a) κ σ
 size:a≤144500

namespace ClipGate

theorem blend(h₁:ClipGate a w l u r t z n m L₀ s₁ f κ ε τ σ)
  (h₂:ClipGate a w v u r t z n m L₀ s₂ f κ ε τ σ)
  (hp:0≤p₀)(hq:0≤q₀)(hs:p₀+q₀=1)
  (hb:(b:ℚ)=p₀*l+q₀*v)(he:s=p₀*s₁+q₀*s₂):
  ClipGate a w b u r t z n m L₀ s f κ ε τ σ:=by
 have hh:=ClipcostH_blend hs hb he u
 have hk:=Clipself_blend hs hb he u
 have hm:=ClipcostM_blend hs hb he u (a+3) (w+3)
 have h₀:=blend_pos h₁.pos h₂.pos hp hq hs hh
 refine⟨blend_le h₁.first h₂.first hp hq (blend_const hs _) he,
  blend_le h₁.second h₂.second hp hq (blend_const hs _) he,h₀,
  blend_le h₁.cap h₂.cap hp hq hk (blend_const hs _),
  blend_le h₁.horizontal h₂.horizontal hp hq (blend_const hs _) ?_,h₁.vertical,
  blend_le h₁.margin h₂.margin hp hq ?_ (blend_const hs _),
  Valid.blend h₁.valid h₂.valid hp hq hs h₀ h₁.pos h₂.pos hh hk
   (ClipcostM_blend hs hb he ..) (Clipcenter_blend hs hb he ..) (occupancy_blend hp hq hs hb ..),h₁.size⟩
 · rw[he];ring
 rw[hm];ring

variable(h:ClipGate a w b u r t z n m L₀ s f κ ε τ σ)
include h

theorem gauge_for{j:ℕ}(hu:3≤u)(hb:b≤292)
  (hl:1≤l)(hl':l≤292)(he:l*s=j):
  ∃B:Box Coord,∃l,ClipGauge B b u l s:=by
 exact Clipgauge hu hb h.first h.second hl hl' he

theorem fit(hg:ClipGauge B b u l s)(ht:0≤τ)(hε:0<ε):
  CoupledMargin B b u l a w n f κ ε:=by
 have hl:0<(l:ℚ):=Nat.cast_pos.mpr hg.speed.pos
 refine⟨hε,τ,ht,?_,?_,?_⟩
 · rw[div_mul_eq_mul_div,le_div_iff₀ hl]
   have h₁:=mul_le_mul_of_nonneg_left h.horizontal hl.le
   have h₂:=congrArg (fun x=>τ*x) hg.hor
   linarith only[h₁,h₂]
 · rw[hg.vert,Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ hl.ne']
   exact h.vertical
 rw[hg.mixed_eq]
 exact h.margin

end ClipGate

end
section
variable{s κ ε τ f σ:ℚ}{l v:ℕ}
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
theorem clip_bracket{s₁ s₂:ℕ}(hl:l≤b)(hv:b≤v)(hc:v≤292):
  ∃(p q:ℚ) (i j:ℕ),0≤p∧0≤q∧p+q=1∧(b:ℚ)=p*l+q*v ∧
   1≤ i∧i≤292∧i*(p*s₁+q*s₂)=(j:ℚ):=by
 rcases lt_or_eq_of_le (hl.trans hv) with ht|ht
 · have h₀:(0:ℚ)<(v:ℚ)-l:=sub_pos.mpr (by exact_mod_cast ht)
   have h₁:(l:ℚ)≤b:=by exact_mod_cast hl
   have h₂:(b:ℚ)≤v:=by exact_mod_cast hv
   refine⟨((v:ℚ)-b)/(v-l),((b:ℚ)-l)/(v-l),v-l,(v-b)*s₁+(b-l)*s₂,
    div_nonneg (sub_nonneg.mpr h₂) h₀.le,div_nonneg (sub_nonneg.mpr h₁) h₀.le,
    ?_,?_,by omega,by omega,?_⟩
   · field_simp
     ring
   · field_simp
     ring
   rw[Nat.cast_sub ht.le,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hv,
    Nat.cast_sub hl]
   field_simp
 have he:b=l:=by omega
 exact⟨1,0,1,s₁,by decide,by decide,by norm_num,by simp[he],
  by decide,by decide,by simp⟩


def ClipLicensed(a w b u r t z n:ℕ)(f σ:ℚ):Prop:=
 ∃(B:Box Coord) (l m L₀:ℕ) (s κ ε τ:ℚ),
  b≤ m∧0<L₀∧L₀≤b∧0<ε∧0≤τ∧ClipGauge B b u l s∧ClipGate a w b u r t z n m L₀ s f κ ε τ σ
theorem ClipLicensed.between{s₁ s₂:ℕ}(hl₀:0<l)
  (h₁:ClipGate a w l u r t z n v l (s₁:ℚ) f κ ε τ σ)
  (h₂:ClipGate a w v u r t z n v l (s₂:ℚ) f κ ε τ σ)
  (hε:0<ε)(hτ:0≤τ)
  (hu:3≤u)(hc:v≤292)(hl:l≤b)(hv:b≤v):
  ClipLicensed a w b u r t z n f σ:=by
 obtain⟨p,q,i,j,hp,hq,hs,hb,hi,hi',he⟩:=clip_bracket (s₁:=s₁) (s₂:=s₂) hl hv hc
 have hh:=ClipGate.blend h₁ h₂ hp hq hs hb rfl
 obtain⟨B,l,hg⟩:=hh.gauge_for hu (hv.trans hc) hi hi' he
 exact⟨B,l,_,_,_,_,_,_,hv,hl₀,hl,hε,hτ,hg,hh⟩

end
section
variable{s κ ε τ f σ:ℚ}{l:ℕ}{P:ℕ→MvPolynomial Coord E→ Prop}
 [Infinite E]
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
theorem ClipGate.deny{L₀:ℕ}(h:ClipGate a w b u r t z n m L₀ s f κ ε τ σ)
  (hh:Supply T y a w a P σ)(hp:Prior D T y a w r t z)
  (he:0<ε)(hτ:0≤τ)(hm:b≤ m)(hl₀:0<L₀)(hb₀:L₀≤b)
  (hg:ClipGauge B b u l s)
  (ht:CoupledTested B H b u l S y e f κ)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0):False:=by
 subst n
 have h₀:0<strength B l b u:=hg.volume_eq.symm ▸ h.pos
 have h₁:=hh.coupled_account hl₀ hb₀ h.size ht hp hS hD (h.fit hg hτ he) hS' h₀
 have h₂:=h.valid S e hS' (fun x hx=>
  ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
   have hd:=ht.model.degree
   rw[hg.first,one_weight] at hd
   exact hd.le) hm)⟩) ht.budget
 simp only[center,hg.volume_eq,hg.mixed_eq] at h₁
 exact h₂.not_ge h₁

theorem ClipLicensed.deny(h:ClipLicensed a w b u r t z n f σ)
  (hh:Supply T y a w a P σ)(hp:Prior D T y a w r t z)
  (hH:TypeCap H b u)(hi:3∈H.vars)(hd:pderiv 3 H≠0)
  (ha:Accessible (Ideal.span {H}))(hf:0<f)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0)
  (hX:∀x∈S,eval (y x) H=0)
  (hc:∀{B:Box Coord}{l:ℕ}{s:ℚ},ClipGauge B b u l s →
   ∀e:J→ℕ,(∀x∈S,H∈thick (y x) (e x))→0 < ∑x∈S,e x →
    B.Scene H S y e (f/(l:ℚ)^2) (117768/(l:ℚ))):False:=by
 obtain⟨B,l,m,L₀,s,κ,ε,τ,hm,hl₀,hb₀,hε,hτ,hg,ha'⟩:=h
 choose e he using fun x=>Exact.of_ne (y x) hH.prime.ne_zero
 have hv (x) (hx:x∈S):0<e x:=(he x).vanishes.mp (hX x hx)
 have hsum:0 < ∑x∈S,e x:=sum_pos hv hS'
 have ht:CoupledTested B H b u l S y e f κ:=
  ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
   hc hg e (fun x _=>(he x).contact) hsum,fun x _=>he x,hv,
   (hg.mixed_eq _ _).le.trans ha'.cap⟩
 exact ha'.deny hh hp hε hτ hm hl₀ hb₀ hg ht hS hn hS' hD

end
end Aster71.Layers
end
noncomputable section
namespace Aster71.Tests
set_option linter.all false
open Layers Raw Census Finset Contact
variable{a b u v i j m n l r t z s w d c A f κ h k p q ε L₀:ℕ}{W V:Trial}{D:Window}{x:ℚ}
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
def Cliphv(b u s:ℕ):=
 let v:=ClipvRate u
 (120*b*v+18*u*s-220*u*v)*v^2

def Clipmv(b u s a w:ℕ):=
 let v:=ClipvRate u
 v*(20*v*(6*u*a+6*w*b)+12*u*w*s-220*u*w*v)



theorem Cliphv_eq(hs:33*ClipvRate u≤ s)(b:ℕ):(Cliphv b u s:ℚ)=ClipcostH b u s:=by
 have he:220*u*ClipvRate u≤120*b*ClipvRate u+18*u*s:=by
  have hx:=Nat.mul_le_mul_left u hs
  nlinarith only[hx,Nat.zero_le (u*ClipvRate u),Nat.zero_le (b*ClipvRate u)]
 unfold Cliphv ClipcostH
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 push_cast
 ring

theorem Clipmv_eq(hs:33*ClipvRate u≤ s)(b a w:ℕ):
  (Clipmv b u s a w:ℚ)=ClipcostM b u s a w:=by
 have he:220*u*w*ClipvRate u≤20*ClipvRate u*(6*u*a+6*w*b)+12*u*w*s:=by
  have hx:=Nat.mul_le_mul_left (u*w) hs
  have hz:=Nat.zero_le (20*ClipvRate u*(6*u*a+6*w*b))
  nlinarith only[hx,hz,Nat.zero_le (u*w*ClipvRate u)]
 unfold Clipmv ClipcostM
 dsimp only
 rw[Nat.cast_mul,Nat.cast_sub he]
 push_cast
 ring
def clipGateI(b u r t z n m L₀ s f κ ε p q j:ℕ):=
 let k:=Clipmv b u s b u
 let c:=Clipmv b u s r t
 let y:=Clipmv b u s 144503 63003
 0<b∧0<u∧z*b≤144500∧z*u≤63000 ∧
  33*ClipvRate u≤ s∧5820≤ s∧k≤κ ∧
  0<q∧144503*20*q≤p*s∧63003*q≤p*ClipvRate u ∧
  117768*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f) ∧
  coupledValidI (occI 144500 63000 b u r t z) (Cliphv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j

instance:Decidable (clipGateI b u r t z n m L₀ s f κ ε p q j):=by
 unfold clipGateI;dsimp only;infer_instance

theorem clipGateI.sound(hg:clipGateI b u r t z n m L₀ s f κ ε p q j):
  ClipGate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) midLongSum:=by
 obtain⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩:=hg
 refine⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
  horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
 · rw[←Cliphv_eq hs]
   exact_mod_cast hg'.1
 · rw[←Clipmv_eq hs]
   exact_mod_cast hk
 · rw[←Clipmv_eq hs]
   exact coupledMargin hg'.2.2.2.1 hq he
 rw[←Cliphv_eq hs,←Clipmv_eq hs,←Clipmv_eq hs,←Clipmv_eq hs,density_eq,
  ←occI_eq hb hu ha hw]
 have hh':Valid (Cliphv b u s) (Clipmv b u s b u) (Clipmv b u s r t)
   (↑(Clipmv b u s 144503 63003+ε+z*Clipmv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
   (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ midLongSum:=coupledValidI.sound hg'
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
 intro J
 exact hh'
def clipWindowI(D:Window)(u r t z n f:ℕ):=
 let κ:=max (Clipmv D.lo u D.left D.lo u) (Clipmv D.hi u D.right D.hi u)
 let s:=min D.left D.right
 let v:=ClipvRate u
 let p:=max (144503*20*v) (63003*s)
 let q:=s*v
 D.hi≤292∧0<D.eps ∧
  clipGateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
  clipGateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance:Decidable (clipWindowI D u r t z n f):=by
 unfold clipWindowI;dsimp only;infer_instance

theorem clipWindowI.sound(h:clipWindowI D u r t z n f)(hu:3≤u)(hl:D.lo≤b)(Cliphv:b≤D.hi):
  ClipLicensed 144500 63000 b u r t z n f midLongSum:=by
 obtain⟨ha,hb,h₁,h₂⟩:=h
 exact ClipLicensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl Cliphv

end Aster71.Tests
end
noncomputable section
namespace Aster71.Layers
set_option linter.all false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {H V D:MvPolynomial Coord E}{M:Motion E Coord}
 {B:Box Coord}{b u i j m n a w q r t z l v:ℕ}
 {f:Family}{T S:Finset K}{y:K→ Coord→E}{e:K→ℕ}
 {A C₀ σ s:ℚ}
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
def ClipCleared(g:MidConcrete k f y)(H:MvPolynomial Coord E)(T:Finset K)
  (b u:ℕ):Prop:=
 ∀{B:Box Coord} {l:ℕ} {s:ℚ},ClipGauge B b u l s →
  ∀P, ¬ ClipBottleneck H g.d T y B l g.rate.c P


end Aster71.Layers
end
noncomputable section
namespace Aster71.Tests
open Layers Raw Census Finset Contact
section
variable{b u i n r t z c:ℕ}
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
def stripClipCover(r t z u n:ℕ):ℕ→ List Window→Bool
 | i,[]=>decide (292< i)
 | i,D::Ds=>decide (D.lo≤ i∧clipWindowI D u r t z n 6172000000) &&
   stripClipCover r t z u n (D.hi+1) Ds

theorem stripClipCover.sound{R:List Window}
  (ht:stripClipCover r t z u n i R=true)(hi:i≤b)
  (hb:b≤292)(hu:3≤u):
  ClipLicensed 144500 63000 b u r t z n 6172000000 midLongSum:=by
 induction R generalizing i with
 | nil=>rw[stripClipCover,decide_eq_true_eq] at ht;omega
 | cons D Ds ih=>
  rw[stripClipCover,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain⟨⟨hl,hg⟩,hn⟩:=ht
  rcases le_or_gt b D.hi with he|he
  · exact hg.sound hu (hl.trans hi) he
  exact ih hn he


def stripClipGrid(r t z c:ℕ):ℕ→ List (List Window)→Bool
 | i,[]=>decide (53< i)
 | i,R::Rs=>decide (coupledLight 151 i r t z) && stripClipCover r t z i (c*i*1000000000000) 151 R && stripClipGrid r t z c (i+1) Rs

theorem stripClipGrid.sound{R:List (List Window)}(ht:stripClipGrid r t z c i R=true)
  (hi:i≤u)(hb:b≤292)(hu:15≤u)(hu':u≤53)(hl:151≤b):
  (occupancy 7619 3284 b u r t z 7619:ℚ)< midShortSum ∧
  ClipLicensed 144500 63000 b u r t z (c*u*1000000000000) 6172000000 midLongSum:=by
 induction R generalizing i with
 | nil=>rw[stripClipGrid,decide_eq_true_eq] at ht;omega
 | cons R Rs ih=>
  rw[stripClipGrid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ht
  rcases eq_or_lt_of_le hi with rfl|hlt
  · exact⟨ht.1.1.sound (by omega),stripClipCover.sound ht.1.2 (by omega) hb (by omega)⟩
  exact ih ht.2 hlt



def stripClipRows0:List (List Window):=[
[⟨151,168,5820,5820,27584549088,1,1⟩,⟨169,186,5820,5820,28543034955,1,1⟩,⟨187,204,5820,5820,29494212863,1,1⟩,⟨205,221,5820,5820,30386455863,1,1⟩,⟨222,239,5820,5820,31325306488,1,1⟩,⟨240,248,5820,5820,31792628617,1,1⟩,⟨249,257,5820,5820,32258629934,1,1⟩,⟨258,266,5820,5820,32723366865,1,1⟩,⟨267,275,5820,5820,33186892529,1,1⟩,⟨276,280,5820,5820,33443901943,1,1⟩,⟨281,284,5820,5820,33649256982,1,1⟩,⟨285,286,5820,5820,33751851746,1,1⟩,⟨287,288,5820,5820,33854392008,1,1⟩,⟨289,290,5820,5820,33956878263,1,1⟩,⟨291,292,5820,5820,34059310997,1,1⟩],
[⟨151,168,5820,5820,29042130160,1,1⟩,⟨169,186,5820,5820,30025381582,1,1⟩,⟨187,221,5820,5820,31917822432,1,1⟩,⟨222,239,5820,5820,32882248652,1,1⟩,⟨240,257,5820,5820,33841352899,1,1⟩,⟨258,275,5820,5820,34795575261,1,1⟩,⟨276,292,5820,5820,35692655561,1,1⟩],
[⟨151,186,5820,5820,31506904732,1,1⟩,⟨187,221,5820,5820,33446518855,1,1⟩,⟨222,257,5820,5820,35419489373,1,1⟩,⟨258,275,5820,5820,36398710934,1,1⟩,⟨276,292,5820,5820,37319545694,1,1⟩],
[⟨151,186,5820,5820,32988463440,1,1⟩,⟨187,221,5820,5820,34973600897,1,1⟩,⟨222,257,5820,5820,36994293413,1,1⟩,⟨258,292,5820,5820,38941424096,1,1⟩],
[⟨151,186,5820,5820,34470769035,1,1⟩,⟨187,221,5820,5820,36499947302,1,1⟩,⟨222,257,5820,5820,38566813127,1,1⟩,⟨258,292,5820,5820,40559500444,1,1⟩],
[⟨151,221,5820,5820,38026295629,1,1⟩,⟨222,292,5820,5820,42174797490,1,1⟩],
[⟨151,221,5820,5820,39553269574,1,1⟩,⟨222,292,5820,5820,43788186392,1,1⟩],
[⟨151,221,5820,5820,41081400085,1,1⟩,⟨222,292,5820,5820,45400414145,1,1⟩],
[⟨151,221,5820,5820,42611141874,1,1⟩,⟨222,292,5820,5820,47012125138,1,1⟩],
[⟨151,221,5820,5820,44142886474,1,1⟩,⟨222,292,5820,5820,48623878287,1,1⟩],
[⟨151,221,5820,5820,45676972666,1,1⟩,⟨222,292,5820,5820,50236160773,1,1⟩],
[⟨151,292,5820,5820,51849399169,1,1⟩],
[⟨151,292,5820,5820,53463968525,1,1⟩],
[⟨151,292,5820,5820,55080199833,1,1⟩],
[⟨151,292,5820,5820,56698386215,1,1⟩],
[⟨151,292,5820,5820,58318788082,1,1⟩],
[⟨151,292,5820,5820,59941637459,1,1⟩],
[⟨151,292,5820,5820,61567141632,1,1⟩],
[⟨151,292,5820,5820,63195486244,1,1⟩],
[⟨151,292,5820,5820,64826837925,1,1⟩],
[⟨151,292,5820,5820,66461346555,1,1⟩],
[⟨151,292,5820,5820,68099147195,1,1⟩],
[⟨151,292,5820,5820,69740361768,1,1⟩],
[⟨151,292,5820,5820,71385100504,1,1⟩],
[⟨151,292,5820,5820,73033463206,1,1⟩],
[⟨151,292,5820,5820,74685540347,1,1⟩],
[⟨151,292,5820,5820,76341414033,1,1⟩],
[⟨151,292,5820,5820,78001158855,1,1⟩],
[⟨151,292,5820,5820,79664842629,1,1⟩],
[⟨151,292,5820,5820,81332527055,1,1⟩],
[⟨151,292,5820,5820,83004268304,1,1⟩],
[⟨151,292,5820,5820,84680117532,1,1⟩],
[⟨151,292,5820,5820,86360121345,1,1⟩],
[⟨151,292,5820,5820,88044322207,1,1⟩],
[⟨151,292,5820,5820,89732758807,1,1⟩],
[⟨151,292,5820,5820,91425466393,1,1⟩],
[⟨151,292,5820,5820,93122477065,1,1⟩],
[⟨151,292,5820,5820,94823820044,1,1⟩],
[⟨151,292,5820,5820,96529521906,1,1⟩]]
set_option maxHeartbeats 40000000 in
theorem stripClipReady0:stripClipGrid 0 0 25 2069 15 stripClipRows0=true:=
  by decide+kernel

def stripClipRows3:List (List Window):=[
[⟨151,186,5820,5820,27654987937,1,1⟩,⟨187,221,5820,5820,29472573202,1,1⟩,⟨222,257,5820,5820,31320605977,1,1⟩,⟨258,292,5820,5820,33099851617,1,1⟩],
[⟨151,186,5820,5820,29095602752,1,1⟩,⟨187,221,5820,5820,30962242558,1,1⟩,⟨222,257,5820,5820,32861627206,1,1⟩,⟨258,292,5820,5820,34691462244,1,1⟩],
[⟨151,221,5820,5820,32449698324,1,1⟩,⟨222,257,5820,5820,34398558768,1,1⟩,⟨258,292,5820,5820,36277152326,1,1⟩],
[⟨151,221,5820,5820,33935958779,1,1⟩,⟨222,292,5820,5820,37858317679,1,1⟩],
[⟨151,221,5820,5820,35421871077,1,1⟩,⟨222,292,5820,5820,39436128335,1,1⟩],
[⟨151,221,5820,5820,36908145903,1,1⟩,⟨222,292,5820,5820,41011573225,1,1⟩],
[⟨151,221,5820,5820,38395383892,1,1⟩,⟨222,292,5820,5820,42585494409,1,1⟩],
[⟨151,221,5820,5820,39884096040,1,1⟩,⟨222,292,5820,5820,44158613665,1,1⟩],
[⟨151,292,5820,5820,45731553378,1,1⟩],
[⟨151,292,5820,5820,47304853137,1,1⟩],
[⟨151,292,5820,5820,48878983054,1,1⟩],
[⟨151,292,5820,5820,50454354542,1,1⟩],
[⟨151,292,5820,5820,52031329116,1,1⟩],
[⟨151,292,5820,5820,53610225629,1,1⟩],
[⟨151,292,5820,5820,55191326269,1,1⟩],
[⟨151,292,5820,5820,56774881552,1,1⟩],
[⟨151,292,5820,5820,58361114513,1,1⟩],
[⟨151,292,5820,5820,59950224246,1,1⟩],
[⟨151,292,5820,5820,61542388893,1,1⟩],
[⟨151,292,5820,5820,63137768200,1,1⟩],
[⟨151,292,5820,5820,64736505706,1,1⟩],
[⟨151,292,5820,5820,66338730612,1,1⟩],
[⟨151,292,5820,5820,67944559412,1,1⟩],
[⟨151,292,5820,5820,69554097293,1,1⟩],
[⟨151,292,5820,5820,71167439355,1,1⟩],
[⟨151,292,5820,5820,72784671682,1,1⟩],
[⟨151,292,5820,5820,74405872270,1,1⟩],
[⟨151,292,5820,5820,76031111852,1,1⟩],
[⟨151,292,5820,5820,77660454615,1,1⟩],
[⟨151,292,5820,5820,79293958840,1,1⟩],
[⟨151,292,5820,5820,80931677469,1,1⟩],
[⟨151,292,5820,5820,82573658600,1,1⟩],
[⟨151,292,5820,5820,84219945942,1,1⟩],
[⟨151,292,5820,5820,85870579205,1,1⟩],
[⟨151,292,5820,5820,87525594463,1,1⟩],
[⟨151,292,5820,5820,89185024468,1,1⟩],
[⟨151,292,5820,5820,90848898938,1,1⟩],
[⟨151,292,5820,5820,92517244819,1,1⟩],
[⟨151,292,5820,5820,94190086509,1,1⟩]]
set_option maxHeartbeats 40000000 in
theorem stripClipReady3:stripClipGrid 6 3 16 1900 15 stripClipRows3=true:=
  by decide+kernel

def stripClipRows4:List (List Window):=[
[⟨151,186,5820,5820,26687714951,1,1⟩,⟨187,221,5820,5820,28478328686,1,1⟩,⟨222,239,5820,5820,29391958356,1,1⟩,⟨240,257,5820,5820,30301245505,1,1⟩,⟨258,275,5820,5820,31206569729,1,1⟩,⟨276,292,5820,5820,32058261955,1,1⟩],
[⟨151,186,5820,5820,28083042806,1,1⟩,⟨187,221,5820,5820,29922794726,1,1⟩,⟨222,257,5820,5820,31797102203,1,1⟩,⟨258,292,5820,5820,33604712538,1,1⟩],
[⟨151,186,5820,5820,29478428562,1,1⟩,⟨187,221,5820,5820,31365556121,1,1⟩,⟨222,257,5820,5820,33289420538,1,1⟩,⟨258,292,5820,5820,35145832836,1,1⟩],
[⟨151,186,5820,5820,30874663669,1,1⟩,⟨187,221,5820,5820,32807589978,1,1⟩,⟨222,257,5820,5820,34779365557,1,1⟩,⟨258,292,5820,5820,36682967410,1,1⟩],
[⟨151,221,5820,5820,34249708728,1,1⟩,⟨222,292,5820,5820,38217242932,1,1⟩],
[⟨151,221,5820,5820,35692593488,1,1⟩,⟨222,292,5820,5820,39749611312,1,1⟩],
[⟨151,221,5820,5820,37136819488,1,1⟩,⟨222,292,5820,5820,41280882741,1,1⟩],
[⟨151,221,5820,5820,38582875721,1,1⟩,⟨222,292,5820,5820,42811751360,1,1⟩],
[⟨151,221,5820,5820,40031180314,1,1⟩,⟨222,292,5820,5820,44342815414,1,1⟩],
[⟨151,221,5820,5820,41482092674,1,1⟩,⟨222,292,5820,5820,45874593280,1,1⟩],
[⟨151,292,5820,5820,47407536316,1,1⟩],
[⟨151,292,5820,5820,48942039264,1,1⟩],
[⟨151,292,5820,5820,50478448743,1,1⟩],
[⟨151,292,5820,5820,52017070236,1,1⟩],
[⟨151,292,5820,5820,53558173869,1,1⟩],
[⟨151,292,5820,5820,55101999238,1,1⟩],
[⟨151,292,5820,5820,56648759448,1,1⟩],
[⟨151,292,5820,5820,58198644529,1,1⟩],
[⟨151,292,5820,5820,59751824319,1,1⟩],
[⟨151,292,5820,5820,61308450937,1,1⟩],
[⟨151,292,5820,5820,62868660881,1,1⟩],
[⟨151,292,5820,5820,64432576848,1,1⟩],
[⟨151,292,5820,5820,66000309295,1,1⟩],
[⟨151,292,5820,5820,67571957790,1,1⟩],
[⟨151,292,5820,5820,69147612200,1,1⟩],
[⟨151,292,5820,5820,70727353708,1,1⟩],
[⟨151,292,5820,5820,72311255723,1,1⟩],
[⟨151,292,5820,5820,73899384664,1,1⟩],
[⟨151,292,5820,5820,75491800657,1,1⟩],
[⟨151,292,5820,5820,77088558154,1,1⟩],
[⟨151,292,5820,5820,78689706474,1,1⟩],
[⟨151,292,5820,5820,80295290285,1,1⟩],
[⟨151,292,5820,5820,81905350040,1,1⟩],
[⟨151,292,5820,5820,83519922354,1,1⟩],
[⟨151,292,5820,5820,85139040355,1,1⟩],
[⟨151,292,5820,5820,86762733983,1,1⟩],
[⟨151,292,5820,5820,88391030272,1,1⟩],
[⟨151,292,5820,5820,90023953599,1,1⟩],
[⟨151,292,5820,5820,91661525902,1,1⟩]]
set_option maxHeartbeats 40000000 in
theorem stripClipReady4:stripClipGrid 4 4 25 1722 15 stripClipRows4=true:=
  by decide+kernel

def stripClipRows7:List (List Window):=[
[⟨151,168,5820,5820,23644883728,1,1⟩,⟨169,186,5820,5820,24543447146,1,1⟩,⟨187,204,5820,5820,25437911097,1,1⟩,⟨205,221,5820,5820,26279295706,1,1⟩,⟨222,239,5820,5820,27166933664,1,1⟩,⟨240,257,5820,5820,28051549664,1,1⟩,⟨258,266,5820,5820,28492812426,1,1⟩,⟨267,275,5820,5820,28933420888,1,1⟩,⟨276,284,5820,5820,29373404495,1,1⟩,⟨285,292,5820,5820,29763998867,1,1⟩],
[⟨151,186,5820,5820,25839107443,1,1⟩,⟨187,221,5820,5820,27624469250,1,1⟩,⟨222,239,5820,5820,28537854670,1,1⟩,⟨240,257,5820,5820,29448378547,1,1⟩,⟨258,275,5820,5820,30356298373,1,1⟩,⟨276,292,5820,5820,31211591952,1,1⟩],
[⟨151,186,5820,5820,27135913948,1,1⟩,⟨187,221,5820,5820,28969115111,1,1⟩,⟨222,257,5820,5820,30842933141,1,1⟩,⟨258,275,5820,5820,31776022411,1,1⟩,⟨276,292,5820,5820,32655198896,1,1⟩],
[⟨151,186,5820,5820,28434577726,1,1⟩,⟨187,221,5820,5820,30314117594,1,1⟩,⟨222,257,5820,5820,32236274156,1,1⟩,⟨258,292,5820,5820,34096049807,1,1⟩],
[⟨151,186,5820,5820,29735685349,1,1⟩,⟨187,221,5820,5820,31660210715,1,1⟩,⟨222,257,5820,5820,33629286266,1,1⟩,⟨258,292,5820,5820,35535174410,1,1⟩],
[⟨151,221,5820,5820,33008008680,1,1⟩,⟨222,257,5820,5820,35022713350,1,1⟩,⟨258,292,5820,5820,36973441745,1,1⟩],
[⟨151,221,5820,5820,34358029117,1,1⟩,⟨222,292,5820,5820,38411590572,1,1⟩],
[⟨151,221,5820,5820,35710711018,1,1⟩,⟨222,292,5820,5820,39850252993,1,1⟩],
[⟨151,221,5820,5820,37066428781,1,1⟩,⟨222,292,5820,5820,41289972998,1,1⟩],
[⟨151,221,5820,5820,38425503303,1,1⟩,⟨222,292,5820,5820,42731221203,1,1⟩],
[⟨151,221,5820,5820,39788210835,1,1⟩,⟨222,292,5820,5820,44174406678,1,1⟩],
[⟨151,221,5820,5820,41154790128,1,1⟩,⟨222,292,5820,5820,45619886513,1,1⟩],
[⟨151,292,5820,5820,47067973628,1,1⟩],
[⟨151,292,5820,5820,48518943198,1,1⟩],
[⟨151,292,5820,5820,49973037969,1,1⟩],
[⟨151,292,5820,5820,51430472694,1,1⟩],
[⟨151,292,5820,5820,52891437850,1,1⟩],
[⟨151,292,5820,5820,54356102772,1,1⟩],
[⟨151,292,5820,5820,55824618307,1,1⟩],
[⟨151,292,5820,5820,57297119085,1,1⟩],
[⟨151,292,5820,5820,58773725448,1,1⟩],
[⟨151,292,5820,5820,60254545120,1,1⟩],
[⟨151,292,5820,5820,61739674643,1,1⟩],
[⟨151,292,5820,5820,63229200617,1,1⟩],
[⟨151,292,5820,5820,64723200790,1,1⟩],
[⟨151,292,5820,5820,66221744993,1,1⟩],
[⟨151,292,5820,5820,67724895976,1,1⟩],
[⟨151,292,5820,5820,69232710123,1,1⟩],
[⟨151,292,5820,5820,70745238100,1,1⟩],
[⟨151,292,5820,5820,72262525413,1,1⟩],
[⟨151,292,5820,5820,73784612912,1,1⟩],
[⟨151,292,5820,5820,75311537229,1,1⟩],
[⟨151,292,5820,5820,76843331178,1,1⟩],
[⟨151,292,5820,5820,78380024104,1,1⟩],
[⟨151,292,5820,5820,79921642196,1,1⟩],
[⟨151,292,5820,5820,81468208774,1,1⟩],
[⟨151,292,5820,5820,83019744533,1,1⟩],
[⟨151,292,5820,5820,84576267782,1,1⟩],
[⟨151,292,5820,5820,86137794638,1,1⟩]]
set_option maxHeartbeats 40000000 in
theorem stripClipReady7:stripClipGrid 8 7 25 1350 15 stripClipRows7=true:=
  by decide+kernel
end
section
variable{a b u v i j m n l r t z s w d c A f κ h k p q ε L₀:ℕ}{W V:Trial}{D:Window}{x:ℚ}
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
def bridgeSlopes:ℕ→ List SlopeBand
 | 2=>[⟨112,0,44691754320,44691754320⟩,⟨153,31,44168238205,439997495348⟩,⟨181,23,43810715005,337490486434⟩,⟨205,19,43504266548,286109295120⟩,⟨225,17,43248892834,260316549977⟩,⟨247,15,42967981748,234498267463⟩,⟨265,14,42738145405,221499745405⟩,⟨283,13,42508309062,208501223348⟩,⟨303,12,42252935348,195477163920⟩,⟨327,11,41946486891,182402029749⟩,⟨355,10,41588963691,169275820834⟩,⟨370,10,41397433405,169084290548⟩,⟨399,9,41027141520,155945312949⟩,⟨440,8,40503625405,142653111120⟩,⟨462,8,40222714320,142372200035⟩,⟨507,7,39648123462,129028923462⟩,⟨575,6,38779852834,115391967120⟩,⟨613,6,38294642777,114906757063⟩,⟨694,5,37260379234,101103807806⟩,⟨737,5,36711325748,100554754320⟩,⟨847,4,35306770320,86381513178⟩,⟨903,4,34591723920,85666466778⟩,⟨1067,3,32497659462,70803716605⟩,⟨1148,3,31463395920,69769453063⟩,⟨1425,2,27926469977,53463841406⟩,⟨1559,2,26215466091,51752837520⟩,⟨1603,2,25653643920,51191015349⟩]
 | _=>[]
def bridgeValidI(A h k c z d f κ n l j:ℕ):=
 0<h∧0<k∧0<d∧0<f ∧
  (if j=1 then coupledCenteredI A h k c z d f κ n
   else scanSlope coupledBudget A h k z d f κ n 0 (bridgeSlopes j)=true)
instance:Decidable (bridgeValidI A h k c z d f κ n l j):=by unfold bridgeValidI;infer_instance
theorem bridgeValidI.sound(Coupledhv:bridgeValidI A h k c z d f κ n l j):
  Valid h k c z ((d:ℚ)/f) n l A κ midLongSum:=
 by
  obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=Coupledhv
  split at h₅
  · exact coupledCenteredI.sound h₅ h₁ h₂ h₃ h₄ l
  exact scanSlope.valid h₅ h₁ h₃ h₄ coupledBudget_lt c l
def bridgeGateI(b u r t z n m L₀ s f κ ε p q j:ℕ):=
 let k:=Swiftmv b u s b u
 let c:=Swiftmv b u s r t
 let y:=Swiftmv b u s 144503 63003
 0<b∧0<u∧z*b≤144500∧z*u≤63000 ∧
  33*SwiftvRate u≤ s∧5820≤ s∧k≤κ ∧
  0<q∧144503*20*q≤p*s∧63003*q≤p*SwiftvRate u ∧
  117768*y*p*min (6*(720*n)+3*κ*f) (12*(720*n)+κ*f)≤ε^2*f*(q*6*f) ∧
  bridgeValidI (occI 144500 63000 b u r t z) (Swifthv b u s) k c (y+ε+z*c) (720*n) f κ (depthBound 144500 r z L₀) m j

instance:Decidable (bridgeGateI b u r t z n m L₀ s f κ ε p q j):=by
 unfold bridgeGateI;dsimp only;infer_instance

theorem bridgeGateI.sound(hg:bridgeGateI b u r t z n m L₀ s f κ ε p q j):
  SwiftGate 144500 63000 b u r t z n m L₀ s f κ ε ((p:ℚ)/q) midLongSum:=by
 obtain⟨hb,hu,ha,hw,hs,hb',hk,hq,hh,ht,he,hg'⟩:=hg
 refine⟨by exact_mod_cast hs,by exact_mod_cast hb',?_,?_,
  horizontalI hq hh,verticalI hq ht,?_,?_,le_rfl⟩
 · rw[←Swifthv_eq hs]
   exact_mod_cast hg'.1
 · rw[←Swiftmv_eq hs]
   exact_mod_cast hk
 · rw[←Swiftmv_eq hs]
   exact coupledMargin hg'.2.2.2.1 hq he
 rw[←Swifthv_eq hs,←Swiftmv_eq hs,←Swiftmv_eq hs,←Swiftmv_eq hs,density_eq,
  ←occI_eq hb hu ha hw]
 have hh':Valid (Swifthv b u s) (Swiftmv b u s b u) (Swiftmv b u s r t)
   (↑(Swiftmv b u s 144503 63003+ε+z*Swiftmv b u s r t:ℕ)) ((↑(720*n:ℕ):ℚ)/f)
   (depthBound 144500 r z L₀) m (occI 144500 63000 b u r t z) κ midLongSum:=bridgeValidI.sound hg'
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh' ⊢
 intro J
 exact hh'
def bridgeWindowI(D:Window)(u r t z n f:ℕ):=
 let κ:=max (Swiftmv D.lo u D.left D.lo u) (Swiftmv D.hi u D.right D.hi u)
 let s:=min D.left D.right
 let v:=SwiftvRate u
 let p:=max (144503*20*v) (63003*s)
 let q:=s*v
 D.hi≤292∧0<D.eps ∧
  bridgeGateI D.lo u r t z n D.hi D.lo D.left f κ D.eps p q D.first ∧
  bridgeGateI D.hi u r t z n D.hi D.lo D.right f κ D.eps p q D.last

instance:Decidable (bridgeWindowI D u r t z n f):=by
 unfold bridgeWindowI;dsimp only;infer_instance

theorem bridgeWindowI.sound(h:bridgeWindowI D u r t z n f)(hu:3≤u)(hl:D.lo≤b)(Swifthv:b≤D.hi):
  SwiftLicensed 144500 63000 b u r t z n f midLongSum:=by
 obtain⟨ha,hb,h₁,h₂⟩:=h
 exact SwiftLicensed.between h₁.1 h₁.sound h₂.sound (by positivity) (by positivity) hu ha hl Swifthv

end
section
variable{b u i n r t z c:ℕ}
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000
def stripBridgeCover(r t z u n:ℕ):ℕ→ List Window→Bool
 | i,[]=>decide (292< i)
 | i,D::Ds=>decide (D.lo≤ i∧bridgeWindowI D u r t z n 6300000000) &&
   stripBridgeCover r t z u n (D.hi+1) Ds

theorem stripBridgeCover.sound{R:List Window}
  (ht:stripBridgeCover r t z u n i R=true)(hi:i≤b)
  (hb:b≤292)(hu:3≤u):
  SwiftLicensed 144500 63000 b u r t z n 6300000000 midLongSum:=by
 induction R generalizing i with
 | nil=>rw[stripBridgeCover,decide_eq_true_eq] at ht;omega
 | cons D Ds ih=>
  rw[stripBridgeCover,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain⟨⟨hl,hg⟩,hn⟩:=ht
  rcases le_or_gt b D.hi with he|he
  · exact hg.sound hu (hl.trans hi) he
  exact ih hn he


def stripBridgeGrid(r t z c:ℕ):ℕ→ List (List Window)→Bool
 | i,[]=>decide (64< i)
 | i,R::Rs=>decide (coupledLight 151 i r t z) && stripBridgeCover r t z i (c*i*1000000000000) 151 R && stripBridgeGrid r t z c (i+1) Rs

theorem stripBridgeGrid.sound{R:List (List Window)}(ht:stripBridgeGrid r t z c i R=true)
  (hi:i≤u)(hb:b≤292)(hu:54≤u)(hu':u≤64)(hl:151≤b):
  (occupancy 7619 3284 b u r t z 7619:ℚ)< midShortSum ∧
  SwiftLicensed 144500 63000 b u r t z (c*u*1000000000000) 6300000000 midLongSum:=by
 induction R generalizing i with
 | nil=>rw[stripBridgeGrid,decide_eq_true_eq] at ht;omega
 | cons R Rs ih=>
  rw[stripBridgeGrid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ht
  rcases eq_or_lt_of_le hi with rfl|hlt
  · exact⟨ht.1.1.sound (by omega),stripBridgeCover.sound ht.1.2 (by omega) hb (by omega)⟩
  exact ih ht.2 hlt



def stripBridgeRows0:List (List Window):=[
[⟨151,221,5820,5820,124085792463,1,1⟩,⟨222,257,5820,5820,129291754574,1,1⟩,⟨258,292,5820,5820,134219528629,1,2⟩],
[⟨151,221,5820,5820,126123608696,1,1⟩,⟨222,257,5820,5820,131271913251,1,1⟩,⟨258,275,5820,5820,133829017310,1,1⟩,⟨276,284,5820,5820,135103590093,1,1⟩,⟨285,288,5820,5820,135669242937,1,1⟩,⟨289,292,5820,5820,136234397685,1,1⟩],
[⟨151,221,5820,5820,128069718126,1,1⟩,⟨222,257,5820,5820,133252597744,1,1⟩,⟨258,275,5820,5820,135827278984,1,1⟩,⟨276,292,5820,5820,138249418240,1,1⟩],
[⟨151,221,5820,5820,130016784524,1,1⟩,⟨222,257,5820,5820,135233879411,1,1⟩,⟨258,292,5820,5820,140264674837,1,1⟩],
[⟨151,292,5820,5820,142280247230,1,1⟩],
[⟨151,292,5820,5820,144296210713,1,1⟩],
[⟨151,292,5820,5820,146312636429,1,1⟩],
[⟨151,292,5820,5820,148329591649,1,1⟩],
[⟨151,292,5820,5820,150347140027,1,1⟩],
[⟨151,292,5820,5820,152365341840,1,1⟩],
[⟨151,292,5820,5820,154384254207,1,1⟩]]
set_option maxHeartbeats 40000000 in
theorem stripBridgeReady0:stripBridgeGrid 0 0 25 2069 54 stripBridgeRows0=true:=
  by decide+kernel

def stripBridgeRows3:List (List Window):=[
[⟨151,292,5820,5820,129937844268,1,1⟩],
[⟨151,292,5820,5820,131893926283,1,1⟩],
[⟨151,292,5820,5820,133850303269,1,1⟩],
[⟨151,292,5820,5820,135807056540,1,1⟩],
[⟨151,292,5820,5820,137764262790,1,1⟩],
[⟨151,292,5820,5820,139721994407,1,1⟩],
[⟨151,292,5820,5820,141680319778,1,1⟩],
[⟨151,292,5820,5820,143639303551,1,1⟩],
[⟨151,292,5820,5820,145599006886,1,1⟩],
[⟨151,292,5820,5820,147559487685,1,1⟩],
[⟨151,292,5820,5820,149520800802,1,1⟩]]
set_option maxHeartbeats 40000000 in
theorem stripBridgeReady3:stripBridgeGrid 6 3 16 1900 54 stripBridgeRows3=true:=
  by decide+kernel

def stripBridgeRows4:List (List Window):=[
[⟨151,292,5820,5820,125269996654,1,1⟩],
[⟨151,292,5820,5820,127162206557,1,1⟩],
[⟨151,292,5820,5820,129054873109,1,1⟩],
[⟨151,292,5820,5820,130948074063,1,1⟩],
[⟨151,292,5820,5820,132841882733,1,1⟩],
[⟨151,292,5820,5820,134736368302,1,1⟩],
[⟨151,292,5820,5820,136631596108,1,1⟩],
[⟨151,292,5820,5820,138527627903,1,1⟩],
[⟨151,292,5820,5820,140424522088,1,1⟩],
[⟨151,292,5820,5820,142322333939,1,1⟩],
[⟨151,292,5820,5820,144221115803,1,1⟩]]
set_option maxHeartbeats 40000000 in
theorem stripBridgeReady4:stripBridgeGrid 4 4 25 1722 54 stripBridgeRows4=true:=
  by decide+kernel

def stripBridgeRows7:List (List Window):=[
[⟨151,221,5820,5820,105499328476,1,1⟩,⟨222,257,5820,5820,110279797497,1,1⟩,⟨258,275,5820,5820,112660700266,1,1⟩,⟨276,292,5820,5820,114904085530,1,1⟩],
[⟨151,221,5820,5820,107178658203,1,1⟩,⟨222,257,5820,5820,111995349630,1,1⟩,⟨258,292,5820,5820,116655399298,1,1⟩],
[⟨151,221,5820,5820,108859499507,1,1⟩,⟨222,257,5820,5820,113712077399,1,1⟩,⟨258,292,5820,5820,118407551275,1,1⟩],
[⟨151,292,5820,5820,120160611103,1,1⟩],
[⟨151,292,5820,5820,121914644401,1,1⟩],
[⟨151,292,5820,5820,123669713042,1,1⟩],
[⟨151,292,5820,5820,125425875411,1,1⟩],
[⟨151,292,5820,5820,127183186641,1,1⟩],
[⟨151,292,5820,5820,128941698831,1,1⟩],
[⟨151,292,5820,5820,130701461242,1,1⟩],
[⟨151,292,5820,5820,132462520485,1,1⟩]]
set_option maxHeartbeats 40000000 in
theorem stripBridgeReady7:stripBridgeGrid 8 7 25 1350 54 stripBridgeRows7=true:=
  by decide+kernel
end
end Aster71.Tests
end
noncomputable section
namespace Aster71.Contact.JointSeed.Common
set_option linter.all false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a w b u v j:ℕ}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
variable{H F:MvPolynomial Coord E}{fam:Family}{ρ:K →+* k}
variable[CharP E 2130706433][CharP k 2130706433]
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
end Aster71.Contact.JointSeed.Common
end
set_option maxHeartbeats 3500000
set_option maxRecDepth 50000


noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H:Form k}{b u m c:ℕ}{f:Family}{T:Finset K}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
open Aster71.Tests
open JointSeed.Ordinary
variable{D:Form k}{j i r t z n l:ℕ}
end Aster71.Contact.Entry
end
