import ProximityPrize.SubmissionLower.QuadStrongFocus
import ProximityPrize.SubmissionLower.QuadStrongFocus
import ProximityPrize.SubmissionLower.QuadCompressed
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.QuadTaylor.Rank
open MvPolynomial
open Aster71.Plane.Quad
variable{k:Type} [Field k]
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
set_option maxHeartbeats 500000
set_option maxRecDepth 4500
private theorem rewind_lower(R:Form k):lower (restore R)=R:=by
 induction R using MvPolynomial.induction_on with
 | C c=>simp[restore,lower_C,insert_C]
 | add P Q hp hq=>rw[map_add,map_add,hp,hq]
 | mul_X P i hp=>
  rw[map_mul,map_mul,hp]
  cases i using Fin.cases
  · simp[restore,lower_C,insert_X]
  · simp[restore,lower_X]

private theorem lower_dvd{r:Polynomial k}(hr:r≠0)
  {P:Aux k}{A:MvPolynomial (Fin 3) E}{R:Form k}
  (hp:A*C (ν r)=map ν P)(hd:R∣lower P):
  map ν (restore R)∣A:=by
 have h:=map_dvd (map ν) (map_dvd restore hd)
 rw[restore_lower,←hp] at h
 have hn:=(map_ne_zero_iff ν (IsFractionRing.injective (Polynomial k) E)).mpr hr
 obtain⟨W,hW⟩:=h
 refine⟨W*C ((ν r)⁻¹),?_⟩
 rw[←mul_assoc,←hW,mul_assoc,←map_mul,mul_inv_cancel₀ hn,map_one,mul_one]

theorem primitive_lower{G:B E}{P Q:Aux k}{r:Polynomial k}(hr:r≠0)
  (hd:level (some 2) G=1)
  (hp:headP G*C (ν r)=map ν P)(hq:headQ G*C (ν r)=map ν Q)
  (hg:Irreducible G):∀R:Form k,0<degreeOf 2 R→R∣lower Q→ ¬ R∣lower P:=by
 intro R hv hrQ hrP
 have hu:=head_coprime hg hd (lower_dvd hr hp hrP) (lower_dvd hr hq hrQ)
 have hv':0<degreeOf 1 (map ν (restore R)):=by
  rw[degreeOf_eq_sup,support_map_of_injective _ (IsFractionRing.injective (Polynomial k) E),
   ←degreeOf_eq_sup]
  have ht:=degree_lower (restore R) 1
  rw[rewind_lower] at ht
  exact hv.trans_le ht
 obtain⟨W,hW⟩:=isUnit_iff_exists_inv.mp hu
 have hn:map ν (restore R)*W≠0:=by rw[hW];exact one_ne_zero
 have hz:=congrArg (degreeOf 1) hW
 rw[degreeOf_mul_eq (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),degreeOf_one] at hz
 omega

end Aster71.Plane.QuadTaylor.Rank
end
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Quad
open MvPolynomial Aster71.Plane.QuadTaylor
open scoped Classical nonZeroDivisors
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
def Aligned(Q:Form k)(e:A E):Prop:=
 ∃(m:ℕ) (R B:Form k),Q=R^m*B∧degreeOf 2 B=0 ∧
  degreeOf 2 R≤1∧degreeOf 3 R=0∧degreeOf 1 R≤degreeOf 0 e∧map ν (restore R)∣e

def ExtraVertical(Q:Form k)(H:MvPolynomial (Fin 4) E):=
 ∃(R B:Form k) (j:ℕ),0<j∧Q=R^j*B∧degreeOf 2 B=0 ∧
  degreeOf 1 R≤18∧degreeOf 2 R≤1∧degreeOf 3 R=0 ∧
  map ν (restore R)∣(lastEquiv H).coeff 2

theorem Aligned.layered{Q:Form k}{e:A E}(h:Aligned Q e):Layered Q:=by
 obtain⟨m,R,B,he,hb,hr,hr',_⟩:=h
 exact⟨m,R,B,he,hb,hr,hr'⟩

theorem Aligned.extra{Q:Form k}{H:MvPolynomial (Fin 4) E}
  (h:Aligned Q ((lastEquiv H).coeff 2))(hpos:0<degreeOf 2 Q)(hE:degreeOf 0 ((lastEquiv H).coeff 2)≤18):ExtraVertical Q H:=by
 obtain⟨m,R,B,he,hb,hr,hr',hd,hdv⟩:=h
 refine⟨R,B,m,?_,he,hb,hd.trans hE,hr,hr',hdv⟩
 by_contra h
 simp[he,Nat.eq_zero_of_not_pos h,hb] at hpos

theorem Aligned.shrink{e:A E}{Q:Form k}{α:k}(h:Aligned ((MvPolynomial.X 0-C α)*Q) e)
  (hq:Q≠0):Aligned Q e:=by
 obtain⟨m,R,B,h,hB,hR,hR',hy,hE⟩:=h
 have hp:=time_prime α
 have hdiv:=hp.dvd_mul.mp (show MvPolynomial.X 0-C α∣R^m*B from ⟨Q,h.symm⟩)
 rcases hdiv with hr|hb
 · cases m with
   | zero=>exact(hp.not_dvd_one (by simpa using hr)).elim
   | succ m=>
    obtain⟨r,hr'⟩:=hp.dvd_of_dvd_pow hr
    have hz:r≠0:=by
     intro hr₀
     rw[hr',hr₀,mul_zero,zero_pow (by omega),zero_mul] at h
     exact mul_ne_zero hp.ne_zero hq h
    rw[hr',degreeOf_mul_eq hp.ne_zero hz] at hR hR' hy
    refine⟨m+1,r,(MvPolynomial.X 0-C α)^m*B,?_,?_,by omega,by omega,by omega,?_⟩
    · apply mul_left_cancel₀ hp.ne_zero
      rw[h,hr',mul_pow,pow_succ (MvPolynomial.X 0-C α)]
      ring
    · apply Nat.eq_zero_of_le_zero
      have hdeg:degreeOf 2 ((MvPolynomial.X 0-C α):Form k)≤0:=by
       refine(degreeOf_sub_le ..).trans ?_
       simp[degreeOf_X_of_ne,show(2:Fin 4)≠0 by decide]
      exact(degreeOf_mul_le ..).trans (by
       rw[hB,add_zero];exact(degreeOf_pow_le ..).trans (by simp[Nat.eq_zero_of_le_zero hdeg]))
    · exact dvd_trans (map_dvd (map ν) (map_dvd restore (show r∣R from
       ⟨_,hr'.trans (mul_comm ..)⟩))) hE
 · obtain⟨b,hb'⟩:=hb
   have hz:b≠0:=by
    intro hb₀
    rw[hb',hb₀,mul_zero,mul_zero] at h
    exact mul_ne_zero hp.ne_zero hq h
   rw[hb',mul_left_comm] at h
   rw[hb',degreeOf_mul_eq hp.ne_zero hz] at hB
   exact⟨m,R,b,mul_left_cancel₀ hp.ne_zero h,by omega,hR,hR',hy,hE⟩

private theorem extract_power(R:A E)(hR:R≠0)(hr:0<R.degreeOf 1)
  (F:A E)(hF:F≠0):∃n:ℕ, ∃S:A E,F=R^n*S∧ ¬R∣S:=by
 by_cases he:R∣F
 · obtain⟨G,hG⟩:=he
   have hG₀:G≠0:=fun hz=>hF (by simp[hG,hz])
   obtain⟨n,S,hS,hn⟩:=extract_power R hR hr G hG₀
   exact⟨n+1,S,by rw[hG,hS,pow_succ' R n,mul_assoc],hn⟩
 · exact⟨0,F,by simp,he⟩
termination_by F.degreeOf 1
decreasing_by
 rw[hG,degreeOf_mul_eq hR hG₀]
 omega

private theorem exists_vertical_factor(Q:A E)(hQ:0<Q.degreeOf 1):
  ∃R:A E,Prime R∧R∣Q∧0<R.degreeOf 1:=by
 induction Q using WfDvdMonoid.induction_on_irreducible with
 | zero=>simp at hQ
 | unit U hU=>
  obtain⟨a,_,rfl⟩:=isUnit_iff_eq_C_of_isReduced.mp hU
  simp at hQ
 | mul G R hG hR ih=>
  by_cases hd:0<R.degreeOf 1
  · exact⟨R,hR.prime,dvd_mul_right _ _,hd⟩
  rw[degreeOf_mul_eq hR.ne_zero hG] at hQ
  obtain⟨T,hT,hTG,hTd⟩:=ih (by omega)
  exact⟨T,hT,dvd_mul_of_dvd_right hTG _,hTd⟩

private theorem divisor_degree_le{F G:A E}(hG:G≠0)(h:F∣G)(i:Fin 3):
  F.degreeOf i≤G.degreeOf i:=by
 obtain⟨T,rfl⟩:=h
 have hf:F≠0:=fun h=>hG (by simp[h])
 have ht:T≠0:=fun h=>hG (by simp[h])
 rw[degreeOf_mul_eq hf ht]
 omega

private theorem v_split{e Q:A E}(hq:Q≠0)
  (hx:0<degreeOf 1 Q→VerticalSource Q e):
  ∃(m:ℕ) (R B:A E),Q=R^m*B∧degreeOf 1 B=0 ∧
   degreeOf 1 R≤1∧degreeOf 2 R=0∧degreeOf 0 R≤degreeOf 0 e∧R∣e:=by
 by_cases hd:0<Q.degreeOf 1
 · obtain⟨he,ht,hs,hf⟩:=hx hd
   obtain⟨R,hR,hRQ,hRd⟩:=exists_vertical_factor Q hd
   obtain⟨m,B,hQ,hB⟩:=extract_power R hR.ne_zero hRd Q hq
   have hRe:=hf R hR hRQ hRd
   have hRdeg:=divisor_degree_le he hRe 1
   have hRseed:=divisor_degree_le he hRe 2
   refine⟨m,R,B,hQ,?_,hRdeg.trans ht,by omega,divisor_degree_le he hRe 0,hRe⟩
   by_contra! hb
   have hbpos:0<B.degreeOf 1:=by omega
   obtain⟨T,hT,hTB,hTd⟩:=exists_vertical_factor B hbpos
   have hTQ:T∣Q:=by rw[hQ];exact dvd_mul_of_dvd_right hTB _
   obtain⟨G,heq⟩:=hRe
   have hg:G≠0:=fun eg=>he (by simp[heq,eg])
   have hg₀:G.degreeOf 1=0:=by
    rw[heq,degreeOf_mul_eq hR.ne_zero hg] at ht
    omega
   have htE:=hf T hT hTQ hTd
   rw[heq] at htE
   have hTR:T∣R:=(hT.dvd_mul.mp htE).resolve_right <| by
    intro hfG
    have:=divisor_degree_le hg hfG 1
    omega
   exact hB ((hT.irreducible.dvd_symm hR.irreducible hTR).trans hTB)
 · exact⟨0,1,Q,by simp,by omega,by simp,by simp,by simp,one_dvd _⟩

private theorem clear_aligned{e:A E}(P Q R B:A E)(m:ℕ)(hQ:Q=R^m*B)
  (hB:degreeOf 1 B=0)(hR:degreeOf 1 R≤1)(hR':degreeOf 2 R=0)(hy:degreeOf 0 R≤degreeOf 0 e)(hd:R∣e):
  ∃S T:Aux k, ∃r:Polynomial k,r≠0 ∧
   P*C (ν r)=map ν S∧Q*C (ν r)=map ν T∧Aligned (lower T) e:=by
 obtain⟨A₀,_,s,hs,hA,_⟩:=clear_pair (k:=k) P P
 obtain⟨R₀,B₀,t,ht,hR₀,hB₀⟩:=clear_pair (k:=k) R B
 refine⟨A₀*C (t^(m+1)),R₀^m*(B₀*C s),s*t^(m+1),
  mul_ne_zero hs (pow_ne_zero _ ht),?_,?_,?_⟩
 · rw[map_mul,map_mul,map_mul,map_C,←hA,mul_assoc]
 · simp only[hQ,map_mul,map_pow,map_C,←hR₀,←hB₀,mul_pow,pow_succ]
   ring
 · rw[map_mul,map_pow,map_mul]
   refine⟨m,lower R₀,lower B₀*lower (C s),rfl,?_,(degree_clear hR₀ 1).trans hR,
    Nat.eq_zero_of_le_zero ((degree_clear hR₀ 2).trans hR'.le),(degree_clear hR₀ 0).trans hy,?_⟩
   · rw[lower_C]
     exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le ..).trans
      (Nat.add_le_add ((degree_clear hB₀ 1).trans hB.le) (deg_time 1 s)))


   · rw[restore_lower,←hR₀]
     have hn:IsUnit (C (ν t):A E):=
      ((map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr ht).isUnit.map C
     exact(associated_mul_unit_left _ _ hn).dvd_iff_dvd_left.mpr hd
variable{a w l:ℕ}

private theorem clean_marked_v{Φ:Type} [Field Φ][Algebra E Φ]
  {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{G:B E}{e:A E}{i:ℕ}{Mark:Form k→ Prop}
  (shrink:∀(α:k) p,Mark ((MvPolynomial.X 0-C α)*p)→Mark p)(Z₀:k→ Polynomial k→ Prop)(P Q:Form k)
  (hne:Q≠0)(hp:Boxed P a w l)(hq:Boxed Q a w l)
  (hi:degreeOf 2 Q≤ i)(hl:Aligned Q e)(hM:Mark P)(hN:Mark Q)(hc₀:Rank.Aligned φ G P Q)(hvpr:∀R:Form k,0<degreeOf 2 R→R∣Q→ ¬ R∣P)(hs:∀s Y₀,Z₀ s Y₀→sample s Y₀ Q*Y₀.derivative.derivative=sample s Y₀ P):
  ∃P Q:Form k,Q≠0 ∧
   (∀R∈({P,Q}:Set (Form k)),degreeOf 1 R≤a∧degreeOf 2 R≤w ∧
    degreeOf 3 R≤l) ∧
   (∀α:k, ¬ (MvPolynomial.X 0-C α∣P∧MvPolynomial.X 0-C α∣Q)) ∧
   Aligned Q e∧degreeOf 2 Q≤ i∧Mark P∧Mark Q∧Rank.Aligned φ G P Q∧(∀R:Form k,0<degreeOf 2 R→R∣Q→ ¬ R∣P)∧ ∀s Y₀,Z₀ s Y₀→sample s Y₀ Q*Y₀.derivative.derivative=sample s Y₀ P:=by
 generalize hd:degreeOf 0 Q=d
 induction d using Nat.strong_induction_on generalizing P Q with
 | ind d ih=>
  by_cases hh:∀α:k, ¬ (MvPolynomial.X 0-C α∣P∧MvPolynomial.X 0-C α∣Q)
  · refine⟨P,Q,hne,?_,hh,hl,hi,hM,hN,hc₀,hvpr,hs⟩
    intro R hR
    rcases hR with rfl|hR
    · exact hp
    · rw[show R=Q from hR]
      exact hq
  push Not at hh
  obtain⟨α,⟨P',rfl⟩,⟨Q',rfl⟩⟩:=hh
  have hs':=left_ne_zero_of_mul hne
  have hq':=right_ne_zero_of_mul hne
  have hdeg:degreeOf 0 Q'<d:=by
   have hj:=degreeOf_add_le 0 ((MvPolynomial.X 0-C α):Form k) (C α)
   rw[sub_add_cancel,degreeOf_X_self,degreeOf_C] at hj
   rw[degreeOf_mul_eq hs' hq'] at hd
   omega
  refine ih _ hdeg P' Q' hq' (hp.shrink hs') (hq.shrink hs')
   (by rw[degreeOf_mul_eq hs' hq'] at hi;omega) (hl.shrink hq') (shrink α _ hM) (shrink α _ hN) (Rank.aligned_shrink hc₀)
   (fun R hr hq hp=>hvpr R hr (dvd_mul_of_dvd_right hq _) (dvd_mul_of_dvd_right hp _)) ?_ rfl
  intro s Y₀ hY
  have hb:=hs s Y₀ hY
  rw[map_mul,map_mul,mul_assoc] at hb
  refine mul_left_cancel₀ ?_ hb
  rw[map_sub,sample_X,sample_C]
  exact Polynomial.X_sub_C_ne_zero α



variable{Φ:Type} [Field Φ][Algebra E Φ]
  {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{F:Subfield Φ}
  {U V:Polynomial Φ}{δ:Derivation ℤ Φ Φ}

local notation "ξ" => algebraMap E Φ

private theorem clear_marked_v{e:A E} [CharP E 2130706433]
  (hU:QuietRow F δ U)(hV:QuietRow F δ V)
  (hc:∀c:E,ξ c∈F)
  (hy₀:φ (MvPolynomial.X 0)∈F)(hy₁:φ (MvPolynomial.X 1)∈F)(hy₂:φ (MvPolynomial.X 2)∉F)
  (G:B E)(hg:Irreducible G)(hz:0<degreeOf 1 (headQ G)→VerticalSource (headQ G) e)
  (hd:level (some 2) G=1)
  (hy:level (some 0) G≤a)(hv:level (some 1) G≤30)
  (ht:G.natDegree≤l)(hp:Pencil U V (G.map (frontMap φ))):
  ∃P Q:Form k,Q≠0 ∧
   (∀R∈({P,Q}:Set (Form k)),degreeOf 1 R≤a∧degreeOf 2 R≤30 ∧
    degreeOf 3 R≤l) ∧
   (∀α:k, ¬ (MvPolynomial.X 0-C α∣P∧MvPolynomial.X 0-C α∣Q)) ∧
   Aligned Q e∧degreeOf 2 Q≤degreeOf 1 (headQ G)∧Marked φ U V P∧Marked φ U V Q∧Rank.Aligned φ G P Q∧(∀R:Form k,0<degreeOf 2 R→R∣Q→ ¬ R∣P)∧ ∀(s:k) (Y₀:Polynomial k),
    (G.map (eval ![ν Y₀,ν Y₀.derivative,ν Y₀.derivative.derivative])).eval (ν (Polynomial.C s))=0 →
    sample s Y₀ Q*Y₀.derivative.derivative=sample s Y₀ P:=by
 obtain⟨hf,hsol⟩:=solve_heads G hd hy hv ht
 let P:=headP G
 let Q:=headQ G
 have hq:Q≠0:=headQ_ne hd
 obtain⟨m,R,B,hQ,hB,hR,hR',hyR,hRE⟩:=v_split hq hz
 obtain⟨S,T,r,hr,hS,hT,hl⟩:=clear_aligned (k:=k) P Q R B m hQ hB hR hR' hyR hRE
 have hs:Pencil U V (-back φ P+Polynomial.C (φ (MvPolynomial.X 2))*back φ Q):=by
  rw[read_head hd] at hp
  rw[neg_add_eq_sub,mul_comm]
  exact hp
 have hh:∀i,(-back φ P).coeff i∈F:=fun i=>by
  rw[Polynomial.coeff_neg]
  exact F.neg_mem (back_coeff hc hy₀ hy₁ P i)
 obtain⟨hP,hQ'⟩:=Pencil.separate hU hV hy₂ hh (back_coeff hc hy₀ hy₁ Q) hs
 have hP':Pencil U V (back φ P):=by simpa using hP.scale (-1)
 refine clean_marked_v (marked_shrink (φ:=φ) (U:=U) (V:=V)) _
  (lower S) (lower T) (neq_clear hr hT hq) ?_ ?_ (degree_clear hT 1) hl
  (marked_lower _ hS hP') (marked_lower _ hT hQ') (Rank.aligned_lower hr hd hS hT) (Rank.primitive_lower hr hd hS hT hg) ?_

 · obtain⟨j₀,j₁,j₂⟩:=hf P (by simp[P])
   exact⟨(degree_clear hS 0).trans j₀,(degree_clear hS 1).trans j₁,
    (degree_clear hS 2).trans j₂⟩
 · obtain⟨j₀,j₁,j₂⟩:=hf Q (by simp[Q])
   exact⟨(degree_clear hT 0).trans j₀,(degree_clear hT 1).trans j₁,
    (degree_clear hT 2).trans j₂⟩
 · intro s Y₀ he
   apply IsFractionRing.injective (Polynomial k) E
   rw[map_mul,sample_clear hT,sample_clear hS,mul_right_comm,hsol _ _ _ _ he]

end Aster71.Plane.Quad
end
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Plane.Quad
open MvPolynomial Aster71.Plane.QuadTaylor
open scoped nonZeroDivisors
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
variable{Φ:Type} [Field Φ][Algebra E Φ]
  {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{F:Subfield Φ}
  {U V:Polynomial Φ}{δ:Derivation ℤ Φ Φ}
local notation "ξ" => algebraMap E Φ
open IsLocalRing
local notation "pc" => Polynomial.C
local notation "κ" => RingHom.comp (algebraMap E Φ) (algebraMap (Polynomial k) E)
theorem compressed_pair_rank{e:A E} [CharP k 2130706433][CharP E 2130706433][CharP Φ 2130706433]
  (hU:QuietRow F δ U)(hV:QuietRow F δ V)
  (hd:∀p:Polynomial k,δ (κ p)=κ p.derivative)
  (hc:∀c:E,ξ c∈F)
  (hy:φ (MvPolynomial.X 0)∈F)(hv:φ (MvPolynomial.X 1)∈F)
  (hy':δ (φ (MvPolynomial.X 0))=φ (MvPolynomial.X 1))(hv':δ (φ (MvPolynomial.X 1))=φ (MvPolynomial.X 2))(hw:φ (MvPolynomial.X 2)∉F)
  (G:B E)(hg:Irreducible G)(hz:0<degreeOf 1 (headQ G)→VerticalSource (headQ G) e)
  (hx:level (some 2) G=1)(ha:level (some 0) G≤85)
  (hr:level (some 1) G≤30)(ht:G.natDegree≤359)
  (hU':U.natDegree≤G.natDegree)(hV':V.natDegree≤G.natDegree)
  (hp:Pencil U V (G.map (frontMap φ))):
  ∃P Q:Form k,Q≠0 ∧
   (∀R∈({P,Q}:Set (Form k)),degreeOf 1 R≤85∧degreeOf 2 R≤30 ∧
    degreeOf 3 R≤359) ∧
   (∀α:k, ¬ (MvPolynomial.X 0-C α∣P∧MvPolynomial.X 0-C α∣Q)) ∧
   Aligned Q e∧Compressed P Q∧degreeOf 2 Q≤degreeOf 1 (headQ G)∧Rank.Aligned φ G P Q∧Marked φ U V P∧Marked φ U V Q∧(∀R:Form k,0<degreeOf 2 R→R∣Q→ ¬ R∣P)∧ ∀(s:k) (Y₀:Polynomial k),
    (G.map (eval ![ν Y₀,ν Y₀.derivative,ν Y₀.derivative.derivative])).eval (ν (Polynomial.C s))=0 →
    sample s Y₀ Q*Y₀.derivative.derivative=sample s Y₀ P:=by
 obtain⟨P,Q,hQ,hb,hi,hq,hdeg,h₁,h₂,hA₀,hvpr,hs⟩:=
  clear_marked_v (k:=k) hU hV hc hy hv hw G hg hz hx ha hr ht hp
 refine⟨P,Q,hQ,hb,hi,hq,(fun β=> ?_),hdeg,hA₀,h₁,h₂,hvpr,hs⟩
 obtain⟨R,ι,A,B,hA,hB,hrows⟩:=
  marked_rows hU hV hd hc hy hv hy' (by rw[hv'];exact hw) β
 have h₀:=(max_le hU' hV').trans ht
 have hP₀:=hrows P (hb P (by simp)) h₁
 have hQ₀:=hrows Q (hb Q (by simp)) h₂
 by_cases h:A=0
 · subst A
   exact⟨_,inferInstance,ι,1,B,one_ne_zero,by simp,hB.trans h₀,shift_empty hP₀,shift_empty hQ₀⟩
 exact⟨_,inferInstance,ι,A,B,h,hA.trans h₀,hB.trans h₀,hP₀,hQ₀⟩

theorem compressed_pair_v{e:A E} [CharP k 2130706433][CharP E 2130706433][CharP Φ 2130706433]
  (hU:QuietRow F δ U)(hV:QuietRow F δ V)
  (hd:∀p:Polynomial k,δ (κ p)=κ p.derivative)
  (hc:∀c:E,ξ c∈F)
  (hy:φ (MvPolynomial.X 0)∈F)(hv:φ (MvPolynomial.X 1)∈F)
  (hy':δ (φ (MvPolynomial.X 0))=φ (MvPolynomial.X 1))(hv':δ (φ (MvPolynomial.X 1))=φ (MvPolynomial.X 2))(hw:φ (MvPolynomial.X 2)∉F)
  (G:B E)(hg:Irreducible G)(hz:0<degreeOf 1 (headQ G)→VerticalSource (headQ G) e)
  (hx:level (some 2) G=1)(ha:level (some 0) G≤85)
  (hr:level (some 1) G≤30)(ht:G.natDegree≤359)
  (hU':U.natDegree≤G.natDegree)(hV':V.natDegree≤G.natDegree)
  (hp:Pencil U V (G.map (frontMap φ))):
  ∃P Q:Form k,Q≠0 ∧
   (∀R∈({P,Q}:Set (Form k)),degreeOf 1 R≤85∧degreeOf 2 R≤30 ∧
    degreeOf 3 R≤359) ∧
   (∀α:k, ¬ (MvPolynomial.X 0-C α∣P∧MvPolynomial.X 0-C α∣Q)) ∧
   Aligned Q e∧Compressed P Q∧degreeOf 2 Q≤degreeOf 1 (headQ G)∧ ∀(s:k) (Y₀:Polynomial k),
    (G.map (eval ![ν Y₀,ν Y₀.derivative,ν Y₀.derivative.derivative])).eval (ν (Polynomial.C s))=0 →
    sample s Y₀ Q*Y₀.derivative.derivative=sample s Y₀ P:=by
 obtain⟨P,Q,hQ,hb,hi,hq,hco,hd₀,_,_,_,_,hs⟩:=
  compressed_pair_rank (k:=k) hU hV hd hc hy hv hy' hv' hw G hg hz hx ha hr ht hU' hV' hp
 exact⟨P,Q,hQ,hb,hi,hq,hco,hd₀,hs⟩

end Aster71.Plane.Quad
end
