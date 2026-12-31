import ProximityPrize.SubmissionLower.JetA
import ProximityPrize.SubmissionLower.LegacyPart104
import ProximityPrize.SubmissionLower.JetGlobalRank
import Mathlib.Algebra.BigOperators.Fin
import ProximityPrize.SubmissionLower.JetTelescope
import ProximityPrize.SubmissionLower.BevelPile
import ProximityPrize.SubmissionLower.JetVanish
import ProximityPrize.SubmissionLower.Vault107
import ProximityPrize.SubmissionLower.JetQuick
import ProximityPrize.SubmissionLower.JetGrant1091
import ProximityPrize.SubmissionLower.Windows107
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option autoImplicit false
noncomputable section
namespace Aster71.Jet
section
set_option autoImplicit false
section
namespace Initial
open Polynomial
variable{k:Type} [Field k]

private def center(γ η:Polynomial k):JetPoly k:=
 liftX γ*axis 2^2+liftX η*axis 0

private def eraseW:JetPoly k →+* JetPoly k:=
 plug (fun i=>if i=1 then 0 else axis i)

private theorem plug_ground(v:Fin 3→JetPoly k)(a:k):
  plug v (C (MvPolynomial.C a))=C (MvPolynomial.C a):=by
 simp[plug]

private theorem plug_coordinate(v:Fin 3→JetPoly k)(i:Fin 3):
  plug v (axis i)=v i:=by
 simp[plug,axis]

private theorem plug_indeterminate(v:Fin 3→JetPoly k):
  plug v Polynomial.X=Polynomial.X:=by
 simp[plug]

private theorem plug_lift(v:Fin 3→JetPoly k)(p:Polynomial k):
  plug v (liftX p)=liftX p:=by
 suffices h:(plug v).comp liftX=liftX from DFunLike.congr_fun h p
 apply Polynomial.ringHom_ext
 · intro a
   simp only[RingHom.comp_apply,liftX,coe_mapRingHom,map_C,plug_ground]
 · simp only[RingHom.comp_apply,liftX,coe_mapRingHom,map_X,plug_indeterminate]

private theorem erase_shift(γ η:Polynomial k)(m:ℕ):
  eraseW (shift γ η m (axis 1))=center γ η:=by
 simp[eraseW,shift,plug_coordinate,plug_lift,center]

private theorem shift_delta(γ η:Polynomial k)(m:ℕ):
  shift γ η m (axis 1-center γ η)=Polynomial.X^m*axis 1:=by
 simp[shift,center,plug_coordinate,plug_lift]

private theorem delta_dvd(γ η:Polynomial k)(m:ℕ)(P:JetPoly k):
  axis 1-center γ η∣P-eraseW (shift γ η m P):=by
 let I:=Ideal.span {axis 1-center γ η}
 let q:=Ideal.Quotient.mk I
 have hw:q (axis 1)=q (center γ η):=
  Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (dvd_refl _))
 have hh:q=q.comp (eraseW.comp (shift γ η m)):=by
  apply Polynomial.ringHom_ext
  · suffices h:q.comp C=(q.comp (eraseW.comp (shift γ η m))).comp C from
     fun a=>DFunLike.congr_fun h a
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only[RingHom.comp_apply,shift,eraseW,plug_ground]
    · intro i
      change q (axis i)=q (eraseW (shift γ η m (axis i)))
      by_cases hi:i=1
      · rw[hi,erase_shift,hw]
      · simp only[shift,eraseW,plug_coordinate,ite_eq_right hi]
  · simp only[RingHom.comp_apply,shift,eraseW,plug_indeterminate]
 exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp
  (show q P=q (eraseW (shift γ η m P)) from DFunLike.congr_fun hh P))

private theorem constant_delta(γ η:Polynomial k):
  (axis 1-center γ η).coeff 0=theta γ η:=by
 simp[center,theta,axis,liftX,coeff_map,pow_two]

private theorem shifted_once{γ η:Polynomial k}{m M:ℕ}{P:JetPoly k}
  (hM:0<M)(hd:Polynomial.X^M∣shift γ η m P):
  ∃Q:JetPoly k,P.coeff 0=theta γ η*Q.coeff 0∧Polynomial.X^(M-m)∣shift γ η m Q:=by
 obtain⟨Q,hQ⟩:=delta_dvd γ η m P
 have he:Polynomial.X^M∣eraseW (shift γ η m P):=by
  obtain⟨S,hS⟩:=hd
  exact⟨eraseW S,by rw[hS,map_mul,map_pow,show eraseW (Polynomial.X:JetPoly k)=Polynomial.X from plug_indeterminate _]⟩
 refine⟨Q, ?_, ?_⟩
 · have h:=congrArg (fun p:JetPoly k=>p.coeff 0) hQ
   rw[coeff_sub,X_pow_dvd_iff.mp he 0 hM,sub_zero,mul_coeff_zero,constant_delta] at h
   exact h
 · have hg:Polynomial.X^M∣shift γ η m (eraseW (shift γ η m P)):=by
    obtain⟨S,hS⟩:=he
    exact⟨shift γ η m S,by rw[hS,map_mul,map_pow,show shift γ η m Polynomial.X=Polynomial.X from plug_indeterminate _]⟩
   have h:=dvd_sub hd hg
   rw[←map_sub,hQ,map_mul,shift_delta,mul_assoc] at h
   apply X_pow_dvd_iff.mpr
   intro i hi
   have hz:=X_pow_dvd_iff.mp h (i+m) (by omega)
   rw[coeff_X_pow_mul,axis,coeff_C_mul] at hz
   exact(mul_eq_zero.mp hz).resolve_left (MvPolynomial.X_ne_zero _)

private theorem initial_dvd{γ η:Polynomial k}{m M j:ℕ}{P:JetPoly k}
  (hj:∀i<j,i*m<M)(hd:Polynomial.X^M∣shift γ η m P):
  theta γ η^j∣P.coeff 0:=by
 induction j generalizing M P with
 | zero=>simp
 | succ j ih=>
  have hM:0<M:=by simpa using hj 0 (by omega)
  obtain⟨Q,hQ,hdQ⟩:=shifted_once hM hd
  have hj':∀i<j,i*m<M-m:=by
   intro i hi
   have h:=hj (i+1) (by omega)
   rw[Nat.succ_mul] at h
   omega
  rw[hQ,pow_succ']
  exact mul_dvd_mul_left _ (ih hj' hdQ)

theorem shift_coeff_dvd{γ η:Polynomial k}{m M r:ℕ}{P:JetPoly k}
  (hm:0< m)(hr:r<M)(hp:Polynomial.X^r∣P)(hd:Polynomial.X^M∣shift γ η m P):
  theta γ η^((M-r+m-1)/m)∣P.coeff r:=by
 obtain⟨Q,rfl⟩:=hp
 rw[map_mul,map_pow,show shift γ η m Polynomial.X=Polynomial.X from plug_indeterminate _] at hd
 have h:Polynomial.X^(M-r)∣shift γ η m Q:=by
  apply X_pow_dvd_iff.mpr
  intro i hi
  simpa only[coeff_X_pow_mul] using X_pow_dvd_iff.mp hd (i+r) (by omega)
 have hk:(Polynomial.X^r*Q).coeff r=Q.coeff 0:=by simpa using coeff_X_pow_mul Q r 0
 rw[hk]
 apply initial_dvd _ h
 intro i hi
 have:=(Nat.lt_div_iff_mul_lt hm).mp hi
 omega

section
open MvPolynomial
variable{γ η:Polynomial k}

private theorem w_mem:
  Finsupp.single 1 1∈(theta γ η).support:=by
 simp[theta,MvPolynomial.mem_support_iff,MvPolynomial.coeff_X,MvPolynomial.coeff_X_pow,
  MvPolynomial.coeff_C_mul,Finsupp.single_eq_single_iff]

private theorem y_mem(hg:γ.coeff 0≠0):
  Finsupp.single 2 2∈(theta γ η).support:=by
 simp[theta,MvPolynomial.mem_support_iff,MvPolynomial.coeff_X,MvPolynomial.coeff_X_pow,
  MvPolynomial.coeff_C_mul,Finsupp.single_eq_single_iff,hg]

private theorem u_mem(he:η.coeff 0≠0):
  Finsupp.single 0 1∈(theta γ η).support:=by
 simp[theta,MvPolynomial.mem_support_iff,MvPolynomial.coeff_X,MvPolynomial.coeff_X_pow,
  MvPolynomial.coeff_C_mul,Finsupp.single_eq_single_iff,he]

private theorem weight3(x y z:ℕ)(d:Fin 3 →₀ ℕ):
  Finsupp.weight ![x,y,z] d=d 0*x+d 1*y+d 2*z:=by
 rw[Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_three]
 simp

private theorem weight_trim{R:Slice k}{j B M:ℕ}(v:Fin 3→ℕ)
  (ht:B≤weightedTotalDegree v (theta γ η))
  (hp:∀d∈(theta γ η^j*R).support,Finsupp.weight v d≤M):
  ∀d∈R.support,Finsupp.weight v d+j*B≤M:=by
 intro d hd
 have hθ:theta γ η≠0:=support_nonempty.mp ⟨_,w_mem⟩
 have hR:R≠0:=support_nonempty.mp ⟨_,hd⟩
 have hM:weightedTotalDegree v (theta γ η^j*R)≤M:=Finset.sup_le_iff.mpr hp
 have hb:j*B≤weightedTotalDegree v (theta γ η^j):=by
  clear hM hp
  induction j with
  | zero=>simp
  | succ j ih=>
   rw[pow_succ,Koala73.Loom.weight_mul _ (pow_ne_zero _ hθ) hθ,Nat.succ_mul]
   exact Nat.add_le_add ih ht
 rw[Koala73.Loom.weight_mul _ (pow_ne_zero _ hθ) hR,add_comm] at hM
 exact(Nat.add_le_add (le_weightedTotalDegree _ hd) hb).trans hM

set_option maxHeartbeats 600000 in
theorem good_of_mul{A L w l j:ℕ}{R:Slice k}
  (hu:γ.coeff 0≠0∨η.coeff 0≠0)
  (hs:Good A L w l 0 (theta γ η^j*R)):
  Good A L w l j R:=by
 have hw (v:Fin 3→ℕ):v 1≤weightedTotalDegree v (theta γ η):=by
  simpa only[Finsupp.weight_single,one_smul] using
   le_weightedTotalDegree v (w_mem (γ:=γ) (η:=η))
 have hh:2≤weightedTotalDegree ![2,1,1] (theta γ η):=by
  rcases hu with h | h
  · simpa[Finsupp.weight_single,two_nsmul] using
     le_weightedTotalDegree ![2,1,1] (y_mem (η:=η) h)
  · simpa[Finsupp.weight_single] using
     le_weightedTotalDegree ![2,1,1] (u_mem (γ:=γ) h)
 intro d hd
 have h₁:=weight_trim (R:=R) (j:=j) (M:=A) ![1,1,0] (hw _) (by
  intro e he
  simpa[weight3] using (hs e he).1) d hd
 have h₂:=weight_trim (R:=R) (j:=j) (M:=L) ![1,2,0] (hw _) (by
  intro e he
  simp only[weight3]
  have:=(hs e he).2.1
  omega) d hd
 have h₃:=weight_trim (R:=R) (j:=j) (M:=w) ![0,1,0] (hw _) (by
  intro e he
  simpa[weight3] using (hs e he).2.2.1) d hd
 have h₄:=weight_trim (R:=R) (j:=j) (M:=l+A) ![2,1,1] hh (by
  intro e he
  simp only[weight3]
  have:=(hs e he).2.2.2.1
  omega) d hd
 have h₅:=weight_trim (R:=R) (j:=j) (M:=l+L) ![2,2,1] (hw _) (by
  intro e he
  simp only[weight3]
  have:=(hs e he).2.2.2.2
  omega) d hd
 simp[weight3] at h₁ h₂ h₃ h₄ h₅
 omega

end
end Initial

theorem shift_initial{k:Type} [Field k]{A L w l m M r:ℕ}{P:JetPoly k}
  {γ η:Polynomial k}(hm:0< m)(hr:r<M)
  (hu:γ.coeff 0≠0∨η.coeff 0≠0)
  (hs:Good A L w l 0 (P.coeff r))(hp:Polynomial.X^r∣P)
  (hd:Polynomial.X^M∣shift γ η m P):
  ∃R,P.coeff r=theta γ η^((M-r+m-1)/m)*R∧Good A L w l ((M-r+m-1)/m) R:=by
 obtain⟨R,hR⟩:=Initial.shift_coeff_dvd hm hr hp hd
 rw[hR] at hs
 exact⟨R,hR,Initial.good_of_mul hu hs⟩

end
section
namespace OldInitial
open Polynomial
variable{k:Type} [Field k]

private def translate:Slice k →+* Slice k:=
 MvPolynomial.eval₂Hom MvPolynomial.C
  (fun i=>if i=0 then MvPolynomial.X 2+MvPolynomial.X 0 else MvPolynomial.X i)

private def back:Slice k →+* Slice k:=
 MvPolynomial.eval₂Hom MvPolynomial.C
  (fun i=>if i=0 then MvPolynomial.X 0-MvPolynomial.X 2 else MvPolynomial.X i)

private def diagonal(ν ρ:ℕ):Slice k →+* JetPoly k:=
 MvPolynomial.eval₂Hom (C.comp MvPolynomial.C)
  (fun i=>if i=0 then Polynomial.X^ν*axis 0 else if i=1 then Polynomial.X^ρ*axis 1 else axis i)

private theorem diagonal_monomial(ν ρ:ℕ)(d:Fin 3 →₀ ℕ)(c:k):
  diagonal ν ρ (MvPolynomial.monomial d c) =
  C (MvPolynomial.monomial d c)*Polynomial.X^(ν*d 0+ρ*d 1):=by
 rw[diagonal,MvPolynomial.eval₂Hom_monomial,MvPolynomial.monomial_eq]
 rw[Finsupp.prod_fintype _ _ (by simp),Finsupp.prod_fintype _ _ (by simp),
   Fin.prod_univ_three,Fin.prod_univ_three]
 simp[axis,mul_pow,pow_mul,pow_add]
 ring

private theorem diagonal_coeff(ν ρ r:ℕ)(f:Slice k)(d:Fin 3 →₀ ℕ):
  ((diagonal ν ρ f).coeff r).coeff d=if r=ν*d 0+ρ*d 1 then f.coeff d else 0:=by
 classical
 conv_lhs=>rw[MvPolynomial.as_sum f,map_sum,finsetSum_coeff,MvPolynomial.coeff_sum]
 simp only[diagonal_monomial,coeff_C_mul_X_pow]
 rw[Finset.sum_eq_single d]
 · split_ifs<;>simp
 · intro b _ hb
   split_ifs<;>simp[MvPolynomial.coeff_monomial,hb]
 · intro hd
   split_ifs<;>simp[MvPolynomial.notMem_support_iff.mp hd]

private theorem plug_coeff(ν ρ r:ℕ)(T:JetPoly k →+* JetPoly k)(S:Slice k →+* Slice k)
  (hx:T Polynomial.X=Polynomial.X)(hc:∀a,T (C a)=diagonal ν ρ (S a))
  (P:JetPoly k)(d:Fin 3 →₀ ℕ):
  ((T P).coeff r).coeff d=if ν*d 0+ρ*d 1≤r then
   (S (P.coeff (r-(ν*d 0+ρ*d 1)))).coeff d else 0:=by
 induction P using Polynomial.induction_on' with
 | add P Q ih1 ih2=>
  simp only[map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,ih1,ih2]
  split<;>simp
 | monomial n a=>
  rw[←C_mul_X_pow_eq_monomial,map_mul,hc,map_pow,hx,coeff_mul_X_pow',
    coeff_C_mul_X_pow]
  split_ifs<;>simp only[diagonal_coeff,map_zero,AddMonoidAlgebra.coeff_zero,
   Finsupp.coe_zero,Pi.zero_apply]<;>(try split_ifs)<;>first | rfl | omega

private theorem diluted_coeff(ν ρ r:ℕ)(P:JetPoly k)(d:Fin 3 →₀ ℕ):
  ((old ν (dilute ρ P)).coeff r).coeff d=if ν*d 0+ρ*d 1≤r then
   (translate (P.coeff (r-(ν*d 0+ρ*d 1)))).coeff d else 0:=by
 have hc:((old ν).comp (dilute ρ)).comp C =
   (diagonal (k:=k) ν ρ).comp translate:=by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp[old,dilute,plug,diagonal,translate]
  · intro i
    fin_cases i<;>simp[old,dilute,plug,diagonal,translate,axis]
 exact plug_coeff ν ρ r ((old ν).comp (dilute ρ)) translate (by simp[dilute])
  (fun a=>DFunLike.congr_fun hc a) P d

private theorem old_coeff(ν r:ℕ)(P:JetPoly k)(d:Fin 3 →₀ ℕ):
  ((old ν P).coeff r).coeff d=if ν*d 0≤r then
   (translate (P.coeff (r-ν*d 0))).coeff d else 0:=by
 have hd:dilute 0=RingHom.id (JetPoly k):=by
  ext a
  all_goals simp[dilute,plug,axis]
  fin_cases a<;>simp
 simpa only[hd,RingHom.id_apply,zero_mul,add_zero] using diluted_coeff ν 0 r P d

section
open MvPolynomial

private theorem unshift(f:Slice k):back (translate f)=f:=by
 suffices h:back.comp translate=RingHom.id (Slice k) from DFunLike.congr_fun h f
 apply MvPolynomial.ringHom_ext
 · intro c
   simp[translate,back]
 · intro i
   fin_cases i<;>simp[translate,back]

private theorem term_source{d:Fin 3 →₀ ℕ}{ν r:ℕ}{P:JetPoly k}
  (hν:0<ν)(ho:Polynomial.X^r∣old ν P)
  (hd:d∈((old ν P).coeff r).support):
  ∃s:ℕ, ∃R:Slice k,
   P.coeff s=(MvPolynomial.X 0-MvPolynomial.X 2)^d 0*R ∧
   d∈(MvPolynomial.X 0^d 0*translate R).support:=by
 let s:=r-ν*d 0
 rw[MvPolynomial.mem_support_iff,old_coeff] at hd
 split_ifs at hd with hr
 · have hR:MvPolynomial.X 0^d 0∣translate (P.coeff s):=by
    rw[MvPolynomial.X_pow_eq_monomial,MvPolynomial.as_sum (translate (P.coeff s))]
    apply Finset.dvd_sum
    intro e he
    rw[MvPolynomial.monomial_dvd_monomial,Finsupp.single_le_iff]
    refine⟨Or.inr ?_,one_dvd _⟩
    by_contra! he0
    have hle:s+ν*e 0<r:=by
     have:=Nat.mul_lt_mul_of_pos_left he0 hν
     dsimp[s]
     omega
    have hz:=Polynomial.X_pow_dvd_iff.mp ho _ hle
    have hz':=old_coeff ν (s+ν*e 0) P e
    rw[hz,ite_eq_left (by omega),Nat.add_sub_cancel] at hz'
    exact MvPolynomial.mem_support_iff.mp he (by simpa using hz'.symm)
   obtain⟨Q,hQ⟩:=hR
   have h:P.coeff s=(MvPolynomial.X 0-MvPolynomial.X 2)^d 0*back Q:=by
    rw[←unshift (P.coeff s),hQ,map_mul,map_pow]
    simp[back]
   refine⟨s,back Q,h, ?_⟩
   have hmem:d∈(translate (P.coeff s)).support:=MvPolynomial.mem_support_iff.mpr hd
   rw[h,map_mul,map_pow,map_sub] at hmem
   have hx:translate (MvPolynomial.X 0:Slice k)-translate (MvPolynomial.X 2) =
     MvPolynomial.X 0:=by simp[translate]
   rwa[hx] at hmem
 · exact(hd rfl).elim

open Koala73.Geometry
private theorem weight3(x y z:ℕ)(d:Fin 3 →₀ ℕ):
  Finsupp.weight ![x,y,z] d=d 0*x+d 1*y+d 2*z:=by
 rw[Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_three]
 simp

private theorem translate_weight{v:Fin 3→ℕ}{M:ℕ}{R:Slice k}
  (hv:v 2≤v 0)(hp:WeightCap v M R):
  WeightCap v M (translate R):=by
 apply hp.substitute translate
 · intro c
   simp only[translate,MvPolynomial.eval₂Hom_C]
   exact WeightCap.const _
 · intro i
   by_cases hi:i=0
   · simp[hi,translate]
     exact((WeightCap.var 2).mono hv).add (WeightCap.var 0)
   · simp[hi,translate]
     exact WeightCap.var _

private theorem residual_weight{R:Slice k}{q B M:ℕ}(v:Fin 3→ℕ)
  (hB:B≤v 0∨B≤v 2)
  (hp:WeightCap v M ((MvPolynomial.X 0-MvPolynomial.X 2)^q*R)):
  ∀e∈R.support,Finsupp.weight v e+q*B≤M:=by
 intro e he
 let f:Slice k:=MvPolynomial.X 0-MvPolynomial.X 2
 have hf:f≠0:=sub_ne_zero.mpr (MvPolynomial.X_injective.ne Dp)
 have hR:R≠0:=support_nonempty.mp ⟨_,he⟩
 have hM:weightedTotalDegree v (f^q*R)≤M:=Finset.sup_le_iff.mpr hp
 have hb:B≤weightedTotalDegree v f:=by
  rcases hB with h | h
  · have hx:Finsupp.single 0 1∈f.support:=by
     simp[f,MvPolynomial.mem_support_iff,MvPolynomial.coeff_X,Finsupp.single_eq_single_iff]
    exact h.trans (by simpa only[Finsupp.weight_single,one_smul] using le_weightedTotalDegree v hx)
  · have hx:Finsupp.single 2 1∈f.support:=by
     simp[f,MvPolynomial.mem_support_iff,MvPolynomial.coeff_X,Finsupp.single_eq_single_iff]
    exact h.trans (by simpa only[Finsupp.weight_single,one_smul] using le_weightedTotalDegree v hx)
 have hq:q*B≤weightedTotalDegree v (f^q):=by
  clear hM hp
  induction q with
  | zero=>simp
  | succ q ih=>
   rw[pow_succ,Koala73.Loom.weight_mul _ (pow_ne_zero _ hf) hf,Nat.succ_mul]
   exact Nat.add_le_add ih hb
 rw[Koala73.Loom.weight_mul _ (pow_ne_zero _ hf) hR,add_comm] at hM
 exact(Nat.add_le_add (le_weightedTotalDegree _ he) hq).trans hM

private theorem transfer_weight{R:Slice k}{d:Fin 3 →₀ ℕ}
  (hd:d∈(translate R).support)(v:Fin 3→ℕ)(hv:v 2≤v 0){c M:ℕ}
  (hp:∀e∈R.support,Finsupp.weight v e+c≤M):
  Finsupp.weight v d+c≤M:=by
 have hR:R≠0:=by rintro rfl;simp at hd
 obtain⟨e,he⟩:=support_nonempty.mpr hR
 have hw:WeightCap v (M-c) R:=fun f hf=>by have:=hp f hf;omega
 have ha:=translate_weight hv hw d hd
 have:=hp e he
 omega

set_option maxHeartbeats 800000 in
private theorem recovered{A L w l:ℕ}{d:Fin 3 →₀ ℕ}{R:Slice k}
  (hs:∀e∈((MvPolynomial.X 0-MvPolynomial.X 2)^d 0*R).support,
   e 0+e 1≤A∧e 0+2*e 1≤L∧e 1≤w∧e 2≤l)
  (hd:d∈(MvPolynomial.X 0^d 0*translate R).support):
  d 0+d 1+0≤A∧d 0+2*(d 1+0)≤L∧d 1+0≤w ∧
  d 2+2*d 0+d 1+2*0≤l+A∧d 2+2*d 0+2*d 1+2*0≤l+L:=by
 let c:=d-Finsupp.single 0 (d 0)
 have hc:c∈(translate R).support:=by
  rw[MvPolynomial.mem_support_iff,MvPolynomial.X_pow_eq_monomial,MvPolynomial.coeff_monomial_mul',
    ite_eq_left (Finsupp.single_le_iff.mpr le_rfl),one_mul] at hd
  exact MvPolynomial.mem_support_iff.mpr hd
 have hA:=residual_weight (R:=R) (q:=d 0) (B:=1) (M:=A) ![1,1,0] Dp
  (fun e he=>by simpa[weight3] using (hs e he).1)
 have hL:=residual_weight (R:=R) (q:=d 0) (B:=1) (M:=L) ![1,2,0] Dp
  (fun e he=>by simpa[weight3,Nat.mul_comm] using (hs e he).2.1)
 have hw:=residual_weight (R:=R) (q:=d 0) (B:=0) (M:=w) ![0,1,0] Dp
  (fun e he=>by simpa[weight3] using (hs e he).2.2.1)
 have hl:=residual_weight (R:=R) (q:=d 0) (B:=1) (M:=l) ![0,0,1] Dp
  (fun e he=>by simpa[weight3] using (hs e he).2.2.2)
 have h₁:=transfer_weight hc _ Dp hA
 have h₂:=transfer_weight hc _ Dp hL
 have h₃:=transfer_weight hc _ Dp hw
 have h₄:=transfer_weight hc ![1,1,1] Dp (c:=2*d 0) (M:=l+A) (by
  intro e he
  have a:=hA e he
  have b:=hl e he
  simp only[weight3] at a b ⊢
  omega)
 have h₅:=transfer_weight hc ![1,2,1] Dp (c:=2*d 0) (M:=l+L) (by
  intro e he
  have a:=hL e he
  have b:=hl e he
  simp only[weight3] at a b ⊢
  omega)
 simp[c,weight3] at h₁ h₂ h₃ h₄ h₅
 omega

end
end OldInitial

theorem old_initial{k:Type} [Field k]{A L w l ν r:ℕ}{P:JetPoly k}
  (hν:0<ν)(hp:Origin A L w l P)(ho:Polynomial.X^r∣old ν P):
  Good A L w l 0 ((old ν P).coeff r):=by
 intro d hd
 obtain⟨s,R,hR,h⟩:=OldInitial.term_source hν ho hd
 apply OldInitial.recovered _ h
 rw[←hR]
 exact hp s

end
section
open OldInitial
theorem old_index{k:Type} [Field k]{ν r:ℕ}(ρ:ℕ)
  (P:JetPoly k)(d:Fin 3 →₀ ℕ)(hd:d∈((old ν (dilute ρ P)).coeff r).support):
  ν*d 0+ρ*d 1≤r:=by
 rw[MvPolynomial.mem_support_iff,diluted_coeff] at hd
 exact of_not_not fun h=>hd (ite_eq_right h)

theorem dilute_origin{k:Type} [Field k]{A L w l:ℕ}{P:JetPoly k}
  (ρ:ℕ)(hp:Origin A L w l P):Origin A L w l (dilute ρ P):=by
 intro r d hd
 have hc:(dilute ρ).comp Polynomial.C =
   (OldInitial.diagonal (k:=k) 0 ρ).comp (RingHom.id (Slice k)):=by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp[dilute,plug,OldInitial.diagonal]
  · intro i
    fin_cases i<;>simp[dilute,plug,OldInitial.diagonal,axis]
 rw[MvPolynomial.mem_support_iff,plug_coeff 0 ρ r (dilute ρ) (RingHom.id (Slice k))
  (by simp[dilute]) (fun a=>DFunLike.congr_fun hc a)] at hd
 split_ifs at hd
 · exact hp _ d (MvPolynomial.mem_support_iff.mpr hd)
 · exact(hd rfl).elim
end
section
set_option maxHeartbeats 750000
namespace Regular
open Polynomial
variable{k:Type} [Field k]
local notation "x" => (Polynomial.X : JetPoly k)
local notation "U" => (axis 0 : JetPoly k)
local notation "W" => (axis 1 : JetPoly k)
local notation "Y₀" => (axis 2 : JetPoly k)

private def shear(f g:Polynomial k):JetPoly k →+* JetPoly k:=
 plug ![U,W-liftX f-liftX g*U,Y₀]

private def target(u v:Polynomial k):JetPoly k →+* JetPoly k:=
 plug ![liftX u*U,liftX v*U+liftX u*W,Y₀]

private theorem hom_ext{T S:JetPoly k →+* JetPoly k}
  (hc:∀p:Polynomial k,T (liftX p)=S (liftX p))
  (hv:∀i,T (axis i)=S (axis i)):T=S:=by
 apply Polynomial.ringHom_ext
 · suffices h:T.comp C=S.comp C from fun a=>DFunLike.congr_fun h a
   apply MvPolynomial.ringHom_ext
   · intro a
     simpa only[RingHom.comp_apply,liftX,coe_mapRingHom,map_C] using hc (C a)
   · exact hv
 · simpa only[liftX,coe_mapRingHom,map_X] using hc Polynomial.X

private theorem shear_back(f g:Polynomial k)(P:JetPoly k):
  shear f g (shear (-f) (-g) P)=P:=by
 suffices h:(shear f g).comp (shear (-f) (-g))=RingHom.id (JetPoly k) from
  DFunLike.congr_fun h P
 apply hom_ext
 · intro p;simp[shear]
 · intro i;fin_cases i<;>simp[shear]
   ring

private theorem shear_origin(f g:Polynomial k){A L w l:ℕ}{P:JetPoly k}
  (hp:Origin A L w l P):Origin A L w l (shear f g P):=by
 have hf:Origin 1 2 1 0 (liftX f):=(origin_liftX f).mono Dp Dp Dp le_rfl
 have hg:Origin 1 2 1 0 (liftX g*U):=
  ((origin_liftX g).mul origin_x₀).mono Dp Dp Dp Dp
 have hu:Origin 1 1 0 0 (shear f g U):=by simpa[shear] using (origin_x₀ (k:=k))
 have hw:Origin 1 2 1 0 (shear f g W):=by
  simpa[shear] using ((origin_x₁ (k:=k)).sub hf).sub hg
 have hy:Origin 0 0 0 1 (shear f g Y₀):=by simpa[shear] using (origin_Y (k:=k))
 rw[P.as_sum_support,map_sum]
 apply Origin.sum
 intro s _
 rw[←C_mul_X_pow_eq_monomial,MvPolynomial.as_sum (P.coeff s),map_sum,Finset.sum_mul,map_sum]
 apply Origin.sum
 intro d hd
 have hterm (c:k):C (MvPolynomial.monomial d c) =
   liftX (C c)*(U^d 0*W^d 1*Y₀^d 2):=by
  rw[MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_three]
  simp[axis,liftX]
 rw[hterm,map_mul,map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow]
 rw[show shear f g x=x from plug_x _,show shear f g (liftX _)=_ from plug_liftX _ _]
 have h:=hp s d hd
 apply((((origin_liftX _).mul (((hu.pow _).mul (hw.pow _)).mul (hy.pow _))).mul
  (origin_x_pow _))).mono<;>omega

private def shearLinear(f g:Polynomial k):JetPoly k →ₗ[k] JetPoly k where
 toFun:=shear f g
 map_add':=map_add _
 map_smul':=fun c P=>plug_smul _ c P

private theorem shear_source(f g:Polynomial k)(A L w l:ℕ):
  (source k A L w l).map (shearLinear f g)=source k A L w l:=by
 ext P
 constructor
 · rintro ⟨Q,hQ,rfl⟩
   exact shear_origin f g hQ
 · intro hp
   exact⟨_,shear_origin (-f) (-g) hp,shear_back f g P⟩

private theorem lift_constant(f:Polynomial k):
  (liftX f).coeff 0=MvPolynomial.C (f.coeff 0):=by
 simp[liftX,coeff_map]

/-- The triangular change of the two target axes is invertible at x = 0. -/
private theorem constant_back{u:Polynomial k}(v:Polynomial k)(hu:u.eval 0≠0)
  (P:JetPoly k):
  let a:=(u.coeff 0)⁻¹
  constantCoeff (target (C a) (C (-(v.coeff 0*a^2))) (target u v P)) =
   constantCoeff P:=by
 let a:=(u.coeff 0)⁻¹
 let z:= -(v.coeff 0*a^2)
 have hu0:u.coeff 0≠0:=by rwa[coeff_zero_eq_eval_zero]
 have he:u.coeff 0*a=1:=mul_inv_cancel₀ hu0
 have hf:v.coeff 0*a+u.coeff 0*z=0:=by
  change _+_*(-(v.coeff 0*a^2))=_
  linear_combination -v.coeff 0*a*he
 suffices h:constantCoeff.comp ((target (C a) (C z)).comp (target u v)) =
   (constantCoeff:JetPoly k →+* Slice k) from DFunLike.congr_fun h P
 apply Polynomial.ringHom_ext
 · suffices heq:(constantCoeff.comp ((target (C a) (C z)).comp (target u v))).comp C =
    (constantCoeff:JetPoly k →+* Slice k).comp C from fun p=>DFunLike.congr_fun heq p
   apply MvPolynomial.ringHom_ext
   · intro c
     simp[target,plug]
   · intro i
     change constantCoeff (target (C a) (C z) (target u v (axis i)))=constantCoeff (axis i)
     have he':(MvPolynomial.C (u.coeff 0):Slice k)*MvPolynomial.C a=1:=by
      rw[←map_mul,he,map_one]
     have hf':(MvPolynomial.C (v.coeff 0):Slice k)*MvPolynomial.C a +
       MvPolynomial.C (u.coeff 0)*MvPolynomial.C z=0:=by
      rw[←map_mul, ←map_mul, ←map_add,hf,map_zero]
     fin_cases i
     · simp[target,lift_constant]
       linear_combination (U).coeff 0*he'
     · simp[target,lift_constant]
       linear_combination (U).coeff 0*hf'+(W).coeff 0*he'
     · simp[target]
 · simp[target]

private theorem target_dvd{u:Polynomial k}(v:Polynomial k)(hu:u.eval 0≠0)
  (M:ℕ)(P:JetPoly k):
  x^M∣target u v P↔x^M∣P:=by
 constructor
 · induction M generalizing P with
   | zero=>simp
   | succ M ih=>
    intro h
    have hx:x∣target u v P:=dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero M)) h
    have hp:x∣P:=by
     apply X_dvd_iff.mpr
     obtain⟨_,hZ⟩:=hx
     change constantCoeff P=0
     have hb:=constant_back v hu P
     dsimp only at hb
     rw[←hb,hZ,map_mul]
     simp[target]
    obtain⟨Q,rfl⟩:=hp
    rw[map_mul,show target u v x=x from plug_x _,pow_succ'] at h
    rw[pow_succ']
    exact mul_dvd_mul_left _ (ih Q ((mul_dvd_mul_iff_left X_ne_zero).mp h))
 · rintro ⟨Q,rfl⟩
   rw[map_mul,map_pow,show target u v x=x from plug_x _]
   exact dvd_mul_right _ _

private theorem factor₂{ν:ℕ}(f:Polynomial k)(hν:0<ν)(hchar:(ν:k)≠0):
  ∃(γ η:Polynomial k) (m ρ:ℕ),0< m∧ρ+m=ν ∧
   (γ.coeff 0≠0∨η.coeff 0≠0)∧f=Polynomial.X^ρ*γ∧η=C (ν:k)*Polynomial.X^(m-1):=by
 classical
 let B:=fun i:ℕ=>Polynomial.X^i∣f
 let ρ:=Nat.findGreatest B (ν-1)
 have hρ:ρ≤ν-1:=Nat.findGreatest_le _
 have hd:Polynomial.X^ρ∣f:=
  Nat.findGreatest_spec (P:=B) (Nat.zero_le (ν-1)) (by simp[B])
 obtain⟨γ,hγ⟩:=hd
 refine⟨γ,C (ν:k)*Polynomial.X^(ν-ρ-1),ν-ρ,ρ,by omega,by omega, ?_,hγ,rfl⟩
 by_cases he:ρ+1=ν
 · right
   rw[show ν-ρ-1=0 by omega]
   simpa using hchar
 · left
   intro hz
   have hx:Polynomial.X∣γ:=X_dvd_iff.mpr hz
   have hle:ρ+1≤ρ:=by
    apply Nat.le_findGreatest (P:=B) (by omega:ρ+1≤ν-1)
    change Polynomial.X^(ρ+1)∣f
    rw[hγ,pow_succ]
    exact mul_dvd_mul_left _ hx
   omega

private theorem comparison{D u f₂ γ η:Polynomial k}{ν m ρ:ℕ}
  (f₀ f₁:Polynomial k)(hD:D=Polynomial.X^ν*u)(hm:0< m)(hs:ρ+m=ν)
  (hγ:f₂=Polynomial.X^ρ*γ)(hη:η=C (ν:k)*Polynomial.X^(m-1))(P:JetPoly k):
  plug (localJets D f₀ f₁ f₂) (shear f₀ f₁ P) =
   target u (u.derivative-f₁*u) (plug (normalizedScaled ν γ η m ρ) P):=by
 have hdd:D.derivative=C (ν:k)*Polynomial.X^(ν-1)*u+Polynomial.X^ν*u.derivative:=by
  rw[hD,derivative_mul,derivative_X_pow]
 have hx:liftX (Polynomial.X:Polynomial k)=x:=by simp[liftX]
 have ha:x^(ν-1)=x^ρ*x^(m-1):=by rw[←pow_add,show ρ+(m-1)=ν-1 by omega]
 have hb:x^ν=x^ρ*x^m:=by rw[←pow_add,hs]
 suffices h:(plug (localJets D f₀ f₁ f₂)).comp (shear f₀ f₁) =
   (target u (u.derivative-f₁*u)).comp (plug (normalizedScaled ν γ η m ρ)) from
  DFunLike.congr_fun h P
 apply hom_ext
 · intro p
   simp only[RingHom.comp_apply,shear,target,plug_liftX]
 · intro i
   fin_cases i
   · simp[shear,localJets,target,normalizedScaled,dilute,hD,hx]
     ring
   · simp[shear,localJets,target,normalizedScaled,dilute]
     rw[hdd,hD,hγ,hη]
     simp only[map_add,map_mul,map_pow,hx,ha,hb]
     ring
   · simp[shear,localJets,target,normalizedScaled,dilute]

private theorem image_equiv{V:Type} [AddCommGroup V][Module k V]
  (S Q R:Submodule k V)(T:V →ₗ[k] V)(hs:S.map T=S)
  (h:∀p,T p∈Q↔p∈R):
  Nonempty (S.map Q.mkQ ≃ₗ[k] S.map R.mkQ):=by
 let F:=Q.mkQ.comp (T.comp S.subtype)
 let G:=R.mkQ.comp S.subtype
 have hF:LinearMap.range F=S.map Q.mkQ:=by
  unfold F
  rw[LinearMap.range_comp,LinearMap.range_comp,
    Submodule.range_subtype,hs]
 have hG:LinearMap.range G=S.map R.mkQ:=by
  unfold G
  rw[LinearMap.range_comp,Submodule.range_subtype]
 have he:LinearMap.ker F=LinearMap.ker G:=by
  ext z
  simp only[LinearMap.mem_ker,F,G,LinearMap.comp_apply,Submodule.mkQ_apply,
   Submodule.Quotient.mk_eq_zero]
  exact h _
 rw[←hF, ←hG]
 exact⟨F.quotKerEquivRange.symm.trans
  ((Submodule.quotEquivOfEq _ _ he).trans G.quotKerEquivRange)⟩

end Regular
open Regular

theorem localJets_regular{k:Type} [Field k]{D u f₀ f₁ f₂:Polynomial k}{ν:ℕ}
  (hD:D=Polynomial.X^ν*u)(hu:u.eval 0≠0)
  (hν:0<ν)(hchar:(ν:k)≠0):
  ∃(γ η:Polynomial k) (m ρ:ℕ),0< m∧ρ+m=ν ∧
   (γ.coeff 0≠0∨η.coeff 0≠0)∧ ∀(A L w l M:ℕ),
   Nonempty (((source k A L w l).map (atLocal (localJets D f₀ f₁ f₂) M).mkQ) ≃ₗ[k]
    ((source k A L w l).map (atLocal (normalizedScaled ν γ η m ρ) M).mkQ)):=by
 obtain⟨γ,η,m,ρ,hm,hs,he,hγ,hη⟩:=factor₂ f₂ hν hchar
 refine⟨γ,η,m,ρ,hm,hs,he,?_⟩
 intro A L w l M
 apply image_equiv _ _ _ (shearLinear f₀ f₁) (shear_source f₀ f₁ _ _ _ _)
 intro P
 rw[mem_atLocal,mem_atLocal]
 change Polynomial.X^M∣plug _ (shear f₀ f₁ P)↔_
 rw[comparison f₀ f₁ hD hm hs hγ hη P]
 exact target_dvd _ hu _ _

end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Contact Banner
open scoped Classical
variable{k:Type} [Field k]
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (σ:=Fin 4) (R:=Polynomial k)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
section

open MvPolynomial
open Finset
variable{D f₀ f₁ f₂:Polynomial k}{P:Labels k}{α:k}

abbrev Rows(k:Type) [Field k]:=MvPolynomial (Fin 2) (JetPoly k)

def rowExp(q:ℕ×ℕ):Fin 2 →₀ ℕ:=
 Finsupp.equivFunOnFinite.symm ![q.1,q.2]

def sideExp(d:Fin 3 →₀ ℕ)(q:ℕ×ℕ):Shape:=
 Finsupp.equivFunOnFinite.symm ![d 0,d 1,q.1,q.2]

def midExp(e:Shape)(i:ℕ):Fin 3 →₀ ℕ:=
 Finsupp.equivFunOnFinite.symm ![e 0,e 1,i]

def rowVars:Fin 4→Rows k:=
 ![C (axis 0),C (axis 1),MvPolynomial.X 0,MvPolynomial.X 1]

def rowCo(α:k):Polynomial k →+* Rows k:=
 (C:JetPoly k →+* Rows k).comp
  (liftX.comp (Polynomial.taylorAlgHom α).toRingHom)

def pack(α:k):Labels k →+* Rows k:=
 Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom (rowCo α) rowVars) (C (axis 2))

theorem pack_LC(α:k)(F:Form k):
  pack α (LC F)=MvPolynomial.eval₂Hom (rowCo α) rowVars F:=by
 change Polynomial.eval₂ _ _ (LC F)=_
 rw[Polynomial.eval₂_C]

theorem pack_co(α:k)(a:Polynomial k):
  pack α (co a)=C (liftX (Polynomial.taylor α a)):=by
 change pack α (LC (cc a))=_
 rw[pack_LC,MvPolynomial.eval₂Hom_C]
 rfl

theorem pack_LX(α:k)(i:Fin 4):pack α (LX i)=rowVars i:=by
 rw[LX,pack_LC,MvPolynomial.eval₂Hom_X']

theorem pack_LV(α:k):pack α LV=C (axis 2):=by
 change Polynomial.eval₂ _ _ LV=_
 rw[Polynomial.eval₂_X]

theorem pack_smul(α:k)(r:k)(P:Labels k):
  pack α (r•P)=r•pack α P:=by
 have e:r•P=co (Polynomial.C r)*P:=by rw[Algebra.smul_def];rfl
 rw[e,map_mul,pack_co,Polynomial.taylor_C,Algebra.smul_def]
 congr 1
 change C (liftX (Polynomial.C r))=C (algebraMap k (JetPoly k) r)
 simp[liftX,Polynomial.algebraMap_apply,MvPolynomial.algebraMap_eq]

def row(α:k)(q:ℕ×ℕ):Labels k →ₗ[k] JetPoly k where
 toFun P:=(pack α P).coeff (rowExp q)
 map_add':=by
  intro P Q
  rw[map_add,MvPolynomial.coeff_add]
 map_smul':=by
  intro r P
  rw[pack_smul,MvPolynomial.coeff_smul]
  rfl

theorem row_eq(α:k)(q:ℕ×ℕ)(P:Labels k):
  row α q P=(pack α P).coeff (rowExp q):=rfl

def shiftedJets(α:k)(D f₀ f₁ f₂:Polynomial k):Fin 3→JetPoly k:=
 localJets (Polynomial.taylor α D) (Polynomial.taylor α f₀)
  (Polynomial.taylor α f₁) (Polynomial.taylor α f₂)

theorem pack_psi(α:k)(D f₀ f₁ f₂:Polynomial k):
  (pack α).comp (psi D f₀ f₁ f₂) =
   (MvPolynomial.map (plug (shiftedJets α D f₀ f₁ f₂))).comp (pack α):=by
 apply Polynomial.ringHom_ext
 · let f:=(pack α).comp (psi D f₀ f₁ f₂)
   let g:=(MvPolynomial.map (plug (shiftedJets α D f₀ f₁ f₂))).comp (pack α)
   have hh:f.comp LC=g.comp LC:=by
    apply MvPolynomial.ringHom_ext
    · intro a
      change pack α (psi D f₀ f₁ f₂ (co a))=MvPolynomial.map _ (pack α (co a))
      rw[psi_co,pack_co,MvPolynomial.map_C,plug_liftX]
    · intro i
      change pack α (psi D f₀ f₁ f₂ (LX i))=MvPolynomial.map _ (pack α (LX i))
      rw[psi_LX,pack_LX]
      fin_cases i<;>simp[jet,rowVars,shiftedJets,localJets,pack_LX,
       pack_LV,pack_co,Polynomial.taylor_derivative]
   exact DFunLike.congr_fun hh
 · simp[psi_LV,pack_LV,shiftedJets,localJets]

theorem row_psi(α:k)(q:ℕ×ℕ)(D f₀ f₁ f₂:Polynomial k)(P:Labels k):
  row α q (psi D f₀ f₁ f₂ P)=plug (shiftedJets α D f₀ f₁ f₂) (row α q P):=by
 rw[row_eq,row_eq,←RingHom.comp_apply,pack_psi,RingHom.comp_apply,MvPolynomial.coeff_map]

end


section

open MvPolynomial
open Finset
variable{D f₀ f₁ f₂:Polynomial k}{P:Labels k}{α:k}

variable{d:Fin 3 →₀ ℕ}{q:ℕ×ℕ}

theorem pack_cell(α:k)(e:Shape)(i:ℕ)(a:Polynomial k):
  pack α (Polynomial.monomial i (monomial e a)) =
   monomial (rowExp (e 2,e 3))
    (liftX (Polynomial.taylor α a)*Polynomial.C (monomial (midExp e i) 1)):=by
 rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,pack_LV,
  monomial_eq,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_four]
 change pack α (LC (cc a*_))*_=_
 rw[map_mul LC,map_mul,map_mul LC,map_mul LC,map_mul LC,
   map_pow LC,map_pow LC,map_pow LC,map_pow LC]
 change pack α (co a)*pack α (LX 0^e 0*LX 1^e 1*LX 2^e 2*LX 3^e 3) *
  C (axis 2)^i=_
 rw[pack_co,monomial_eq,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two,
  monic_monomial_eq,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_three]
 simp only[map_mul,map_pow,pack_LX]
 simp[rowVars,midExp,rowExp,axis]
<;>ring

theorem rowExp_inj:Function.Injective rowExp:=by
 intro q r e
 exact Prod.ext (congrArg (fun t=>t 0) e) (congrArg (fun t=>t 1) e)

theorem mid_side(d:Fin 3 →₀ ℕ)(q:ℕ×ℕ):
  midExp (sideExp d q) (d 2)=d:=by
 ext i
 fin_cases i<;>rfl

theorem side_mid(e:Shape)(i:ℕ):
  sideExp (midExp e i) (e 2,e 3)=e:=by
 ext j
 fin_cases j<;>rfl

theorem mid_side_iff(e:Shape)(i:ℕ)(d:Fin 3 →₀ ℕ)(q:ℕ×ℕ):
  (e 2,e 3)=q∧midExp e i=d↔e=sideExp d q∧i=d 2:=by
 constructor
 · rintro ⟨rfl,rfl⟩
   exact⟨(side_mid e i).symm,rfl⟩
 · rintro ⟨rfl,rfl⟩
   exact⟨rfl,mid_side ..⟩

theorem cell_coeff(P:Polynomial k)(e d:Fin 3 →₀ ℕ)(s:ℕ):
  ((liftX P*Polynomial.C (monomial e 1)).coeff s).coeff d =
   if e=d then P.coeff s else 0:=by
 rw[Polynomial.coeff_mul_C]
 change (((P.map (C:k →+* Slice k)).coeff s)*monomial e 1:Slice k).coeff d=_
 rw[Polynomial.coeff_map]
 rw[coeff_C_mul,coeff_monomial]
 split<;>simp

theorem row_coeff(α:k)(q:ℕ×ℕ)(P:Labels k)
  (s:ℕ)(d:Fin 3 →₀ ℕ):
  ((row α q P).coeff s).coeff d =
   (Polynomial.taylor α ((P.coeff (d 2)).coeff (sideExp d q))).coeff s:=by
 refine Polynomial.induction_on' P ?_ ?_
 · intro P Q hP hQ
   simp only[map_add,Polynomial.coeff_add,MvPolynomial.coeff_add,hP,hQ]
 intro i F
 refine MvPolynomial.induction_on' F ?_ ?_
 · intro e a
   rw[row_eq,pack_cell,coeff_monomial,Polynomial.coeff_monomial,Finsupp.single_apply]
   simp only[rowExp_inj.eq_iff]
   have hh:=mid_side_iff e i d q
   by_cases he:e=sideExp d q∧i=d 2
   · obtain⟨hu,hv⟩:=hh.mpr he
     simp only[if_pos hu,cell_coeff,if_pos hv,if_pos he.2,coeff_monomial,if_pos he.1]
   by_cases hu:(e 2,e 3)=q
   · have hv:midExp e i≠d:=fun hv=>he (hh.mp ⟨hu,hv⟩)
     rw[if_pos hu,cell_coeff,if_neg hv]
     by_cases h:i=d 2
     · have hn:e≠sideExp d q:=fun e=>he ⟨e,h⟩
       simp[h,hn]
     · simp[h]
   · rw[if_neg hu,Polynomial.coeff_zero]
     change (0:k)=_
     by_cases h:i=d 2
     · have hn:e≠sideExp d q:=fun e=>he ⟨e,h⟩
       simp[h,hn]
     · simp[h]
 · intro p q hp hq
   simp only[map_add,Polynomial.coeff_add,MvPolynomial.coeff_add,hp,hq]

theorem lift_cell(a:k)(s:ℕ)(d:Fin 3 →₀ ℕ):
  liftX (Polynomial.monomial s a)*Polynomial.C (monomial d 1) =
   Polynomial.monomial s (monomial d a):=by
 ext t u
 rw[cell_coeff,Polynomial.coeff_monomial,Polynomial.coeff_monomial,
  Finsupp.single_apply,Finsupp.single_apply]
 by_cases h:s=t<;>simp[h]

theorem row_onto(α:k)(q:ℕ×ℕ)(Q:JetPoly k):
  ∃P:Labels k, ∀r,row α r P=if q=r then Q else 0:=by
 refine Polynomial.induction_on' Q ?_ ?_
 · intro P Q hp hq
   obtain⟨A,hA⟩:=hp
   obtain⟨B,hB⟩:=hq
   refine⟨A+B,fun r=> ?_⟩
   rw[map_add,hA,hB]
   split<;>simp
 intro s R
 refine MvPolynomial.induction_on' R ?_ ?_
 · intro d a
   refine⟨Polynomial.monomial (d 2) (monomial (sideExp d q)
    (Polynomial.taylor (-α) (Polynomial.monomial s a))),fun r=> ?_⟩
   rw[row_eq,pack_cell,mid_side,Polynomial.taylor_taylor,add_neg_cancel,
    Polynomial.taylor_zero,lift_cell,coeff_monomial]
   simp only[rowExp_inj.eq_iff]
  <;>rfl
 · intro p q' hp hq
   obtain⟨A,hA⟩:=hp
   obtain⟨B,hB⟩:=hq
   refine⟨A+B,fun r=> ?_⟩
   rw[map_add,hA,hB,map_add]
   split<;>simp

end


section

open MvPolynomial
open Finset
variable{D f₀ f₁ f₂:Polynomial k}{P:Labels k}{α:k}

variable{S:Finset (ℕ×ℕ)}{A L w:ℕ×ℕ→ℕ}{l M:ℕ}

theorem row_support(q:ℕ×ℕ)(d:Fin 3 →₀ ℕ)(P:Labels k)(α:k):
  (∃s,d∈((row α q P).coeff s).support)↔
  sideExp d q∈(P.coeff (d 2)).support:=by
 simp only[MvPolynomial.mem_support_iff,row_coeff]
 let a:=(P.coeff (d 2)).coeff (sideExp d q)
 change (∃s,(Polynomial.taylor α a).coeff s≠0)↔a≠0
 constructor
 · rintro ⟨s,hs⟩ ha
   rw[ha,map_zero,Polynomial.coeff_zero] at hs
   exact hs rfl
 · intro ha
   by_contra! he
   apply ha
   rw[←Polynomial.taylor_eq_zero α]
   exact Polynomial.ext fun s=>(he s).trans (Polynomial.coeff_zero _).symm

theorem shaped_row(α:k):
  P∈shaped k S A L w l↔
   (∀q∈S,row α q P∈source k (A q) (L q) (w q) l) ∧
    (∀q∉S,row α q P=0):=by
 constructor
 · intro hp
   constructor
   · intro q _ s d h
     have h':=(mem_shaped.mp hp _ _ ((row_support q d P α).mp ⟨s,h⟩)).2
     exact h'
   · intro q h
     apply Polynomial.ext
     intro s
     rw[Polynomial.coeff_zero]
     apply MvPolynomial.ext
     intro d
     change _=(0:k)
     by_contra he
     exact h (mem_shaped.mp hp _ _
      ((row_support q d P α).mp ⟨s,MvPolynomial.mem_support_iff.mpr he⟩)).1
 · rintro ⟨h₁,h₂⟩
   apply mem_shaped.mpr
   intro i e he
   have hn:sideExp (midExp e i) (e 2,e 3) ∈
     (P.coeff (midExp e i 2)).support:=by rw[side_mid];exact he
   obtain⟨s,hs⟩:=(row_support _ _ _ α).mpr hn
   have hq:(e 2,e 3)∈S:=by
    by_contra h
    rw[h₂ _ h,Polynomial.coeff_zero] at hs
    simp at hs
   exact⟨hq,(mem_source.mp (h₁ _ hq)) s _ hs⟩

theorem taylor_factor(α:k)(a:Polynomial k)(M:ℕ):
  (Polynomial.X-Polynomial.C α)^M∣a↔
   Polynomial.X^M∣Polynomial.taylor α a:=by
 constructor
 · rintro ⟨q,rfl⟩
   rw[Polynomial.taylor_mul,Polynomial.taylor_pow,Polynomial.taylor_X_sub_C]
   exact dvd_mul_right .. 
 · rintro ⟨q,hq⟩
   have eh:=congrArg (Polynomial.taylor (-α)) hq
   rw[Polynomial.taylor_taylor,neg_add_cancel,Polynomial.taylor_zero,
    Polynomial.taylor_mul,Polynomial.taylor_pow,Polynomial.taylor_X,
    map_neg,←sub_eq_add_neg] at eh
   exact⟨_,eh⟩

theorem rows_dvd(α:k)(P:Labels k)(M:ℕ):
  co (Polynomial.X-Polynomial.C α)^M∣P↔
   ∀q,Polynomial.X^M∣row α q P:=by
 let p:=Polynomial.X-Polynomial.C α
 change (LC (cc p))^M∣ _↔_
 rw[←map_pow,Polynomial.C_dvd_iff_dvd_coeff,←map_pow]
 constructor
 · intro h q
   apply Polynomial.X_pow_dvd_iff.mpr
   intro s hs
   apply MvPolynomial.ext
   intro d
   rw[row_coeff]
   change _=(0:k)
   have hd:=((MvPolynomial.C_dvd_iff_dvd_coeff _ _).mp (h (d 2))) (sideExp d q)
   exact Polynomial.X_pow_dvd_iff.mp ((taylor_factor α _ M).mp hd) s hs
 · intro h i
   rw[MvPolynomial.C_dvd_iff_dvd_coeff]
   intro e
   apply(taylor_factor α _ M).mpr
   apply Polynomial.X_pow_dvd_iff.mpr
   intro s hs
   have hz:=Polynomial.X_pow_dvd_iff.mp (h (e 2,e 3)) s hs
   have he:=row_coeff α (e 2,e 3) P s (midExp e i)
   rw[side_mid,hz] at he
   exact he.symm

theorem shaped_mul(a:Polynomial k)(hp:P∈shaped k S A L w l):
  co a*P∈shaped k S A L w l:=by
 apply mem_shaped.mpr
 intro i e he
 change e∈((LC (cc a)*P).coeff i).support at he
 rw[Polynomial.coeff_C_mul,MvPolynomial.mem_support_iff,coeff_C_mul] at he
 exact mem_shaped.mp hp i e (MvPolynomial.mem_support_iff.mpr (mul_ne_zero_iff.mp he).2)

theorem shaped_onto(α:k)(S:Finset (ℕ×ℕ))
  (A L w:ℕ×ℕ→ℕ)(l:ℕ)
  (Q:∀q:S,source k (A q) (L q) (w q) l):
  ∃P∈shaped k S A L w l, ∀q:S,row α q P=Q q:=by
 have ht (q:S):∃R:Labels k,
   ∀r,row α r R=if (q:ℕ×ℕ)=r then (Q q:JetPoly k) else 0:=
  row_onto α q (Q q)
 choose R hR using ht
 let P:= ∑q:S,R q
 have hp (q:S):row α q P=Q q:=by
  unfold P
  rw[map_sum,Finset.sum_eq_single q]
  · exact(hR _ _).trans (if_pos rfl)
  · intro r _ hr
    exact(hR r q).trans (if_neg (fun h=>hr (Subtype.ext h)))
  · simp
 refine⟨P,(shaped_row α).mpr ⟨?_,?_⟩,hp⟩
 · intro q hq
   rw[hp (⟨q,hq⟩:S)]
   exact(Q ⟨q,hq⟩).property
 intro q hq
 unfold P
 rw[map_sum]
 apply sum_eq_zero
 intro r _
 have hh:(r:ℕ×ℕ)≠q:=by intro e;exact hq (e ▸ r.property)
 exact(hR r q).trans (if_neg hh)

end


section

open MvPolynomial
open Finset
variable{D f₀ f₁ f₂:Polynomial k}{P:Labels k}{α:k}

open Module

theorem stable_shaped(k:Type)[Field k](S:Finset (ℕ×ℕ))
  (A L w:ℕ×ℕ→ℕ)(l:ℕ):Stable (shaped k S A L w l):=
 fun a _ h=>shaped_mul a h

theorem rows_rank{ι:Type} [Fintype ι]{E M:Type}
  [AddCommGroup E][Module k E][AddCommGroup M][Module k M]
  (V U:Submodule k E)(W:ι→ Submodule k M)(T:Submodule k M)
  (p:ι→E →ₗ[k] M)
  (hp:∀x∈V, ∀i,p i x∈W i)
  (he:∀x∈V,x∈U↔ ∀i,p i x∈T)
  (ho:∀y:∀i,W i, ∃x∈V, ∀i,p i x=y i)
  (hf:∀i,residueFinite (W i) T):
  residueFinite V U∧residueRank V U= ∑i,residueRank (W i) T:=by
 unfold residueFinite at hf
 let f:=readPart V U
 let r (i:ι):V →ₗ[k] W i:=
  LinearMap.codRestrict _ ((p i).domRestrict V) (fun x=>hp _ x.property i)
 let g:=LinearMap.pi (fun i:ι=>(readPart (W i) T).comp (r i))
 have hk:LinearMap.ker f=LinearMap.ker g:=by
  apply SetLike.ext
  intro x
  rw[LinearMap.mem_ker,LinearMap.mem_ker]
  change readPart V U x=0↔(fun i=>readPart (W i) T (r i x))=0
  rw[readPart_zero,he _ x.property]
  exact⟨fun h=>funext fun i=>(readPart_zero _).mpr (h i),
   fun h i=>(readPart_zero (r i x)).mp (congrFun h i)⟩
 have hg:Function.Surjective g:=by
  intro y
  choose Q hQ using fun i:ι=>readPart_onto (W i) T (y i)
  obtain⟨x,hx,h⟩:=ho Q
  refine⟨⟨x,hx⟩,?_⟩
  funext i
  change readPart (W i) T (r i ⟨x,hx⟩)=y i
  rw[show r i ⟨x,hx⟩=Q i from Subtype.ext (h i)]
  exact hQ i
 let e:=((f.quotKerEquivOfSurjective (readPart_onto V U)).symm.trans
  (Submodule.quotEquivOfEq _ _ hk)).trans (g.quotKerEquivOfSurjective hg)
 exact⟨Module.Finite.equiv e.symm,e.finrank_eq.trans (Module.finrank_pi_fintype ..)⟩


abbrev jetFinite(W T:Submodule k (JetPoly k)):=
 @residueFinite k _ (JetPoly k) _ _ W T
abbrev jetRank(W T:Submodule k (JetPoly k)):=
 @residueRank k _ (JetPoly k) _ _ W T

theorem rows_rank_labels{ι:Type} [Fintype ι](V U:Submodule k (Labels k))
  (W:ι→ Submodule k (JetPoly k))(T:Submodule k (JetPoly k))
  (p:ι→ Labels k →ₗ[k] JetPoly k)
  (hp:∀x∈V, ∀i,p i x∈W i)
  (he:∀x∈V,x∈U↔ ∀i,p i x∈T)
  (ho:∀y:∀i,W i, ∃x∈V, ∀i,p i x=y i)
  (hf:∀i,jetFinite (W i) T):
  partFinite V U∧partRank V U= ∑i,jetRank (W i) T:=
 @rows_rank k _ ι _ (Labels k) (JetPoly k) _ _ _ _ V U W T p hp he ho hf

theorem shaped_rank(S:Finset (ℕ×ℕ))(A L w:ℕ×ℕ→ℕ)(l:ℕ)
  (D f₀ f₁ f₂:Polynomial k)(α:k)(M:ℕ)
  (hf:∀q:S,jetFinite (source k (A q) (L q) (w q) l)
    (atLocal (shiftedJets α D f₀ f₁ f₂) M)):
  partFinite (shaped k S A L w l) (atFactor D f₀ f₁ f₂ (Polynomial.X-Polynomial.C α) M) ∧
  partRank (shaped k S A L w l) (atFactor D f₀ f₁ f₂ (Polynomial.X-Polynomial.C α) M) =
  ∑q:S,jetRank (source k (A q) (L q) (w q) l)
    (atLocal (shiftedJets α D f₀ f₁ f₂) M):=by
 refine @rows_rank_labels k _ (↥S) _
  (shaped k S A L w l) (atFactor D f₀ f₁ f₂ (Polynomial.X-Polynomial.C α) M)
  (fun q:S=>source k (A q) (L q) (w q) l)
  (atLocal (shiftedJets α D f₀ f₁ f₂) M) (fun q=>row α q)
  (fun P hp q=>((@shaped_row k _ P S A L w l α).mp hp).1 q q.property) ?_
  (shaped_onto α S A L w l) hf
 intro P hp
 rw[mem_atFactor_iff,rows_dvd]
 simp only[row_psi,mem_atLocal]
 constructor
 · exact fun h q=>h q
 intro h q
 by_cases hq:q∈S
 · exact h ⟨q,hq⟩
 rw[((@shaped_row k _ P S A L w l α).mp hp).2 q hq,map_zero]
 exact dvd_zero _

end
end
section
open Module Submodule Finset
open scoped Classical Pointwise
section
set_option linter.all false
set_option maxHeartbeats 510000
variable{k:Type} [Field k]{A L w l M r j m ν ρ:ℕ}{γ η:Polynomial k}
local notation "x" => (Polynomial.X : JetPoly k)

theorem tokens_test{p:Slice k}(hw:w≤A)(hL:2*w≤L)(hl:A≤l):
  p∈tokens k (sites A L w l ν ρ r j)↔
  Good A L w l j p∧ ∀d∈p.support,ν*(d 0+j)+ρ*(d 1+j)≤r:=by
 rw[tokens_iff]
 constructor
 · intro h
   exact⟨fun d hd=>((sites_mem_iff hw hL hl).mp (h hd)).1,
      fun d hd=>((sites_mem_iff hw hL hl).mp (h hd)).2⟩
 · rintro ⟨hp,h⟩ d hd
   exact(sites_mem_iff hw hL hl).mpr ⟨hp d hd,h d hd⟩


theorem old_front(k:Type)[Field k](ρ r:ℕ)(hν:0<ν)
  (hw:w≤A)(hL:2*w≤L)(hl:A≤l):
  front (source k A L w l) (unshifted ν ρ) r =
   tokens k (sites A L w l ν ρ r 0):=by
 ext p
 simp only[front,Submodule.mem_map,Submodule.mem_inf,mem_source,mem_atLocal,plug_unshifted]
 rw[tokens_test hw hL hl]
 constructor
 · rintro ⟨P,⟨hp,hx⟩,rfl⟩
   have h₀:startCoeff (unshifted ν ρ) r P=(old ν (dilute ρ P)).coeff r:=by
    change (plug (unshifted ν ρ) P).coeff r=_
    rw[plug_unshifted]
   rw[h₀]
   exact⟨old_initial hν (dilute_origin ρ hp) hx,old_index ρ P⟩
 · rintro ⟨hp,h⟩
   obtain⟨P,hP,hx,he,_⟩:=meets_scaled (k:=k) (γ:=0) (η:=0) (m:=0) (M:=0)
    hν (by omega) hl h (by omega) hp
   refine⟨P,⟨hP,?_⟩,?_⟩
   · exact hx
   · change (plug (unshifted ν ρ) P).coeff r=p
     simpa only[plug_unshifted,pow_zero,one_mul] using he


theorem round_valid(M r:ℕ)(hm:0<m):M≤r+m*((M-r+m-1)/m):=by
 have h:=Nat.lt_mul_div_succ (M-r+m-1) hm
 rw[Nat.mul_succ] at h
 omega

theorem enough_height{p:Slice k}(hp:Good A L w l j p)(hm:m≤ν)
  (hρ:ρ≤ν)(hM:3*ν*A≤M)(hr:M≤r+m*j):
  ∀d∈p.support,ν*(d 0+j)+ρ*(d 1+j)≤r:=by
 intro d hd
 have h₀:=(hp d hd).1
 have h₁:=Nat.mul_le_mul_left ν (show d 0+j≤A by omega)
 have h₂:=Nat.mul_le_mul hρ (show d 1+j≤A by omega)
 have h₃:=Nat.mul_le_mul hm (show j≤A by omega)
 rw[mul_assoc] at hM
 omega

theorem shift_front(hm:0<m)(hρ:ρ+m=ν)(hr:r<M)(hM:3*ν*A≤M)
  (hu:γ.coeff 0≠0∨η.coeff 0≠0)
  (hw:w≤A)(hL:2*w≤L)(hl:A≤l):
  front (source k A L w l⊓atLocal (normalizedScaled ν γ η m ρ) M)
   (unshifted ν ρ) r =
  (tokens k (sites A L w l ν ρ r ((M-r+m-1)/m))).map
   (LinearMap.mulLeft k (theta γ η^((M-r+m-1)/m))):=by
 have hν:0<ν:=by omega
 have hR:=round_valid M r hm
 ext p
 simp only[front,Submodule.mem_map,Submodule.mem_inf,mem_source,mem_atLocal,plug_unshifted,plug_normalizedScaled]
 constructor
 · rintro ⟨P,⟨⟨hp,hd⟩,hx⟩,rfl⟩
   obtain⟨Q,hQ,hg⟩:=shift_initial hm hr hu
    (old_initial hν (dilute_origin ρ hp) hx) hx hd
   refine⟨Q,?_,?_⟩
   · exact(tokens_test hw hL hl).mpr
      ⟨hg,enough_height hg (by omega) (by omega) hM hR⟩
   · change theta γ η^((M-r+m-1)/m)*Q=(plug (unshifted ν ρ) P).coeff r
     rw[plug_unshifted,hQ]

 · rintro ⟨Q,hQ,rfl⟩
   obtain⟨hg,ht⟩:=(tokens_test hw hL hl).mp hQ
   obtain⟨P,hP,hx,hq,hd⟩:=meets_scaled (γ:=γ) (η:=η)
    hν (by omega) hl ht hR hg
   refine⟨P,⟨⟨hP,?_⟩,?_⟩,?_⟩
   · exact hd
   · exact hx
   · change (plug (unshifted ν ρ) P).coeff r=theta γ η^((M-r+m-1)/m)*Q
     rw[plug_unshifted,hq]

theorem theta_ne_zero(γ η:Polynomial k):theta γ η≠0:=by
 have h:Finsupp.single 1 1∈(theta γ η).support:=by
  simp[theta,MvPolynomial.mem_support_iff,MvPolynomial.coeff_X,MvPolynomial.coeff_X_pow,
   MvPolynomial.coeff_C_mul,Finsupp.single_eq_single_iff]
 intro hz
 simp[hz] at h

theorem mul_shift_rank(U:Submodule k (Slice k))(γ η:Polynomial k)(j:ℕ):
  finrank k (U.map (LinearMap.mulLeft k (theta γ η^j)))=finrank k U:=by
 rw[←LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj]
 exact fun _ _ h=>Subtype.ext (mul_left_cancel₀ (pow_ne_zero j (theta_ne_zero γ η)) h)


end
section
set_option linter.all false
set_option maxHeartbeats 1600000
variable{k:Type} [Field k]{A L w l M r j m ν ρ:ℕ}{γ η:Polynomial k}
local notation "x" => (Polynomial.X : JetPoly k)

theorem finite_nested{E:Type} [AddCommGroup E][Module k E]
  (U V S:Submodule k E)(hu:U≤V)[Module.Finite k (S.map U.mkQ)]:
  Module.Finite k (S.map V.mkQ):=by
 let f:=U.mapQ V (LinearMap.id:E →ₗ[k] E) (by simpa using hu)
 have he:(S.map U.mkQ).map f=S.map V.mkQ:=by
  rw[←Submodule.map_comp]
  rfl
 rw[←he]
 infer_instance

theorem normalized_rank(hm:0<m)(hρ:ρ+m=ν)(hM:3*ν*A≤M)
  (hu:γ.coeff 0≠0∨η.coeff 0≠0)
  (hw:w≤A)(hL:2*w≤L)(hl:A≤l):
  Module.Finite k ((source k A L w l).map (atLocal (normalizedScaled ν γ η m ρ) M).mkQ) ∧
  finrank k ((source k A L w l).map (atLocal (normalizedScaled ν γ η m ρ) M).mkQ) +
   (∑r∈range M,layerSize A L w l ν ρ r ((M-r+m-1)/m)) =
   ∑r∈range M,layerSize A L w l ν ρ r 0:=by
 let S:=source k A L w l
 let u:Fin 3→JetPoly k:=unshifted ν ρ
 let v:=normalizedScaled ν γ η m ρ
 let U:=atLocal u M
 let V:=atLocal v M
 have hν:0<ν:=by omega

 have fle:U≤V:=by
  intro P hP
  change x^M∣plug (unshifted ν ρ) P at hP
  change x^M∣plug (normalizedScaled ν γ η m ρ) P
  rw[plug_unshifted] at hP
  rw[plug_normalizedScaled]
  simpa only[map_pow,shift_x] using map_dvd (shift γ η m) hP
 have h₀ (r:ℕ):Module.Finite k (front S u r) ∧
   finrank k (front S u r)=layerSize A L w l ν ρ r 0:=by
  unfold S u
  rw[old_front k ρ r hν hw hL hl]
  have h:=tokens_rank k (sites A L w l ν ρ r 0)
  exact⟨h.1,h.2.trans (cardinal ..)⟩
 have h₁ (r:ℕ) (hr:r<M):
   Module.Finite k (front (S⊓V) u r) ∧
   finrank k (front (S⊓V) u r)=layerSize A L w l ν ρ r ((M-r+m-1)/m):=by
  unfold S V u v
  rw[shift_front hm hρ hr hM hu hw hL hl]
  have h:=tokens_rank k (sites A L w l ν ρ r ((M-r+m-1)/m))
  haveI:=h.1
  rw[mul_shift_rank]
  exact⟨inferInstance,h.2.trans (cardinal ..)⟩
 obtain⟨f₀,e₀⟩:=iterate_rank S u M (fun r _=>(h₀ r).1)
 obtain⟨f₁,e₁⟩:=iterate_rank (S⊓V) u M (fun r hr=>(h₁ r hr).1)
 haveI f₂:Module.Finite k (S.map V.mkQ):=finite_nested U V S fle
 have eq:=(nested U V S fle).2
 refine⟨f₂,?_⟩
 change finrank k (S.map V.mkQ)+_=_
 rw[show(∑r∈range M,layerSize A L w l ν ρ r ((M-r+m-1)/m)) =
   finrank k ((S⊓V:Submodule k (JetPoly k)).map U.mkQ) from
  (sum_congr rfl fun r hr=>(h₁ r (mem_range.mp hr)).2.symm).trans e₁.symm,←eq]
 exact e₀.trans (sum_congr rfl fun r _=>(h₀ r).2)

end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Contact Banner
open scoped Classical
variable{k:Type} [Field k]
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (σ:=Fin 4) (R:=Polynomial k)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
open MvPolynomial
open Finset
variable{D f₀ f₁ f₂:Polynomial k}{P:Labels k}{α:k}
variable{ν m ρ l a w z p R L M:ℕ}{γ η:Polynomial k}
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
theorem moving_factor(hd:D≠0)(i:factorSet D):
  ∃u:Polynomial k,
   Polynomial.taylor i.val D=Polynomial.X^factorOrd D i*u∧u.eval 0≠0:=by
 obtain⟨u,h⟩:=(taylor_factor i.val D (factorOrd D i)).mp
  (Polynomial.pow_rootMultiplicity_dvd D i.val)
 refine⟨u,h,fun hz=>Polynomial.pow_rootMultiplicity_not_dvd hd i.val ?_⟩
 apply(taylor_factor i.val D (factorOrd D i+1)).mpr
 rw[pow_succ,h]
 exact mul_dvd_mul_left _ (Polynomial.X_dvd_iff.mpr (by
  simpa only[Polynomial.coeff_zero_eq_eval_zero] using hz))

theorem shifted_regular(hd:D≠0)(f₀ f₁ f₂:Polynomial k)(i:factorSet D)
  (hchar:(factorOrd D i:k)≠0):
  ∃(γ η:Polynomial k) (m ρ:ℕ),0< m∧ρ+m=factorOrd D i ∧
   (γ.coeff 0≠0∨η.coeff 0≠0)∧ ∀(A L w l M:ℕ),
   Nonempty (((source k A L w l).map
     (atLocal (shiftedJets i.val D f₀ f₁ f₂) M).mkQ) ≃ₗ[k]
    ((source k A L w l).map
     (atLocal (normalizedScaled (factorOrd D i) γ η m ρ) M).mkQ)):=by
 obtain⟨u,h,h₀⟩:=moving_factor hd i
 unfold shiftedJets
 exact localJets_regular h h₀ (factorOrd_pos D i) hchar

theorem local_rank_from{v:Fin 3→JetPoly k}{A:ℕ}
  (hm:0<m)(hρ:ρ+m=ν)(hM:3*ν*A≤M)
  (hu:γ.coeff 0≠0∨η.coeff 0≠0)
  (hw:w≤A)(hL:2*w≤L)(hl:A≤l)
  (eq:Nonempty (((source k A L w l).map (atLocal v M).mkQ) ≃ₗ[k]
    ((source k A L w l).map (atLocal (normalizedScaled ν γ η m ρ) M).mkQ))):
  jetFinite (source k A L w l) (atLocal v M) ∧
  jetRank (source k A L w l) (atLocal v M) +
   (∑r∈range M,layerSize A L w l ν ρ r ((M-r+m-1)/m)) =
   ∑r∈range M,layerSize A L w l ν ρ r 0:=by
 obtain⟨f⟩:=eq
 obtain⟨hfin,heq⟩:=normalized_rank hm hρ hM hu hw hL hl
 haveI:=hfin
 exact⟨Module.Finite.equiv f.symm,(congrArg (·+_) f.finrank_eq).trans heq⟩

theorem local_limits(hw:2*w≤a)(hL:2*w≤L)(hl:a≤l)(hM:3*ν*a≤M)
  (q:ℕ×ℕ):
  rowW w q≤rowA a q∧2*rowW w q≤rowL L q∧rowA a q≤l ∧
   3*ν*rowA a q≤M:=by
 unfold rowW rowA rowL
 exact⟨by omega,by omega,by omega,
  (Nat.mul_le_mul_left _ (by omega:a-q.2-q.1≤a)).trans hM⟩

theorem flat_slice_rank(f₀ f₁ f₂:Polynomial k)
  (hm:0< m)(hρ:ρ+m=ν)(hu:γ.coeff 0≠0∨η.coeff 0≠0)
  (he:∀(A L w l M:ℕ),
   Nonempty (((source k A L w l).map
     (atLocal (shiftedJets α D f₀ f₁ f₂) M).mkQ) ≃ₗ[k]
    ((source k A L w l).map
     (atLocal (normalizedScaled ν γ η m ρ) M).mkQ)))
  (hw:2*w≤a)(hL:2*w≤L)(hl:a≤l)(hM:3*ν*a≤M):
  let V:=shaped k (rowPairs w z p R) (rowA a) (rowL L) (rowW w) l
  let U:=atFactor D f₀ f₁ f₂ (Polynomial.X-Polynomial.C α) M
  partFinite V U ∧
  partRank V U+ν*((l+1)*flatDepth a w z p R L) =
   M*((l+1)*flatSize a w z p R L)+ν*flatPoles a w z p R L+m*flatP1 a w z p R L:=by
 let T:=atLocal (shiftedJets α D f₀ f₁ f₂) M
 let W (q:ℕ×ℕ):=source k (rowA a q) (rowL L q) (rowW w q) l
 let rank (q:ℕ×ℕ):=jetRank (W q) T
 have local_result (q:ℕ×ℕ):
   let f:=layerSize (rowA a q) (rowL L q) (rowW w q) l ν ρ
   jetFinite (W q) T ∧
    rank q+(∑s∈range M,f s ((M-s+m-1)/m))= ∑s∈range M,f s 0:=by
  obtain⟨h₁,h₂,h₃,h₄⟩:=local_limits hw hL hl hM q
  exact local_rank_from hm hρ h₄ hu h₁ h₂ h₃ (he _ _ _ _ _)
 obtain⟨hfin,hs⟩:=shaped_rank (rowPairs w z p R) (rowA a) (rowL L) (rowW w)
  l D f₀ f₁ f₂ α M (fun q=>(local_result q).1)
 refine⟨hfin,?_⟩
 have h:=rank_all (z:=z) (p:=p) (R:=R) (fun r c=>rank (c,r))
  hw hL hl ((Nat.add_comm ..).trans hρ) hM hm
  (fun r _ c _=>(local_result (c,r)).2)
 rw[hs]
 exact(congrArg (· + ν*((l+1)*flatDepth a w z p R L))
  (rowPairs_sum w z p R rank)).trans h

theorem factor_rank(hd:D≠0)(f₀ f₁ f₂:Polynomial k)(i:factorSet D)
  (hchar:(factorOrd D i:k)≠0):
  ∃m:ℕ,0<m∧m≤factorOrd D i∧ ∀(a w z p R L l M:ℕ),
  2*w≤a→2*w≤L→a≤l→3*factorOrd D i*a≤M →
  let V:=shaped k (rowPairs w z p R) (rowA a) (rowL L) (rowW w) l
  let U:=atFactor D f₀ f₁ f₂ (factorLin D i) M
  partFinite V U ∧
  partRank V U+factorOrd D i*((l+1)*flatDepth a w z p R L) =
   M*((l+1)*flatSize a w z p R L)+factorOrd D i*flatPoles a w z p R L+
    m*flatP1 a w z p R L:=by
 obtain⟨γ,η,m,ρ,hm,hρ,hu,he⟩:=shifted_regular hd f₀ f₁ f₂ i hchar
 exact⟨m,hm,by omega,fun _ _ _ _ _ _ _ _=>
  flat_slice_rank f₀ f₁ f₂ hm hρ hu he⟩

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Finset Module Contact Banner
open scoped Classical
variable{k:Type} [Field k]
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (σ:=Fin 4) (R:=Polynomial k)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{D f₀ f₁ f₂:Polynomial k}{u b:ℕ}{H:Form k}{P:Labels k}
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
theorem factorOrd_cast{q:ℕ} [CharP k q](hd:D≠0)(hs:D.Splits)
  (h:D.natDegree<q)(i:factorSet D):(factorOrd D i:k)≠0:=by
 have hn:factorOrd D i≤D.natDegree:=by
  have ht:=Finset.single_le_sum (f:=factorOrd D) (fun j _=>Nat.zero_le (factorOrd D j))
   (Finset.mem_univ i)
  exact ht.trans_eq (factorOrd_sum hd hs)
 exact(CharP.cast_eq_zero_iff k q _).not.mpr
  (Nat.not_dvd_of_pos_of_lt (factorOrd_pos D i) (hn.trans_lt h))

def panel(k:Type)[Field k](a w z p R L l:ℕ):Submodule k (Labels k):=
 shaped k (rowPairs w z p R) (rowA a) (rowL L) (rowW w) l

theorem stable_panel(k:Type)[Field k](a w z p R L l:ℕ):Stable (panel k a w z p R L l):=
 stable_shaped k _ _ _ _ _

def poleRank(V:Submodule k (Labels k))(D f₀ f₁ f₂:Polynomial k)
  (b:ℕ)(z:factorSet D→ℕ):=
 ∑i,partRank V (atFactor D f₀ f₁ f₂ (factorLin D i) (factorOrd D i*b-z i))

def AllRanks(D f₀ f₁ f₂:Polynomial k)(m:ℕ):Prop:=
 ∀(a w z p R L l b:ℕ) (κ:factorSet D→ℕ),
  2*w≤a→2*w≤L→a≤l→(∀i,3*factorOrd D i*a+κ i≤factorOrd D i*b) →
  let V:=panel k a w z p R L l
  (∀i,partFinite V (atFactor D f₀ f₁ f₂ (factorLin D i) (factorOrd D i*b-κ i))) ∧
   poleRank V D f₀ f₁ f₂ b κ+D.natDegree*((l+1)*flatDepth a w z p R L) +
    (polePart D κ).natDegree*((l+1)*flatSize a w z p R L) =
   D.natDegree*b*((l+1)*flatSize a w z p R L)+D.natDegree*flatPoles a w z p R L +
    m*flatP1 a w z p R L

theorem all_ranks(hd:D≠0)(hs:D.Splits)(f₀ f₁ f₂:Polynomial k)
  (hc:∀i,(factorOrd D i:k)≠0):
  ∃m≤D.natDegree,AllRanks D f₀ f₁ f₂ m:=by
 choose m hm' hm hr using fun i=>factor_rank hd f₀ f₁ f₂ i (hc i)
 refine⟨∑i,m i,m_sum_le hd hs m hm, ?_⟩
 intro a w z p R L l b κ hw hL hl hκ
 let V:=panel k a w z p R L l
 let U i:=atFactor D f₀ f₁ f₂ (factorLin D i) (factorOrd D i*b-κ i)
 have hx (i:factorSet D):=hr i a w z p R L l (factorOrd D i*b-κ i) hw hL hl
  (Nat.le_sub_of_add_le (hκ i))
 exact⟨fun i=>(hx i).1,factor_rank_sum hd hs (fun i=>partRank V (U i)) m κ
  _ _ _ _ b (fun i=>(Nat.le_add_left ..).trans (hκ i)) (fun i=>(hx i).2)⟩

abbrev panelRank(S:Submodule k (Labels k)):= @spaceRank k _ (Labels k) _ _ S
abbrev panelFinite(S:Submodule k (Labels k)):= @spaceFinite k _ (Labels k) _ _ S

variable{a w z p R L a' w' z' p' R' L' l:ℕ}

theorem panels_curtail(hd:D≠0)(hs:D.Splits)(hc:∀i,(factorOrd D i:k)≠0)
  (κ:factorSet D→ℕ)(hk:∀i,κ i≤factorOrd D i*u)
  (hz:∀i,co (factorLin D i)^κ i∣psi D f₀ f₁ f₂ (LC H))
  (hn:∀i, ¬ co (factorLin D i)^(κ i+1)∣psi D f₀ f₁ f₂ (LC H))
  (S:Submodule k (Labels k))(f:Labels k →ₗ[k] Labels k)(hS:panelFinite S)
  (hw:2*w≤a)(hL:2*w≤L)(hl:a≤l)(hb:3*a≤b)
  (hw':2*w'≤a')(hL':2*w'≤L')(hl':a'≤l)(hb':3*a'+u≤b)
  (hf:∀x∈S,f x∈panel k a w z p R L l)
  (hH:∀x∈panel k a' w' z' p' R' L' l,LC H*x∈panel k a w z p R L l):
  ∃m t s:ℕ,m≤D.natDegree ∧
   t+D.natDegree*((l+1)*flatDepth a w z p R L) =
    D.natDegree*b*((l+1)*flatSize a w z p R L)+D.natDegree*flatPoles a w z p R L +
    m*flatP1 a w z p R L ∧
   s+D.natDegree*((l+1)*flatDepth a' w' z' p' R' L') +
     (polePart D κ).natDegree*((l+1)*flatSize a' w' z' p' R' L') =
    D.natDegree*b*((l+1)*flatSize a' w' z' p' R' L')+D.natDegree*flatPoles a' w' z' p' R' L' +
    m*flatP1 a' w' z' p' R' L' ∧
   panelRank S+s≤t+panelRank (@curtail k _ (Labels k) _ _ (atPole D f₀ f₁ f₂ b)
    (panel k a' w' z' p' R' L' l) S (LinearMap.mulLeft k (LC H)) f):=by
 obtain⟨m,hm,hh⟩:=all_ranks hd hs f₀ f₁ f₂ hc
 let V:=panel k a w z p R L l
 let W:=panel k a' w' z' p' R' L' l
 have h₀:=hh a w z p R L l b (fun _=>0) hw hL hl (by
  intro i
  rw[Nat.add_zero,mul_comm 3,mul_assoc]
  exact Nat.mul_le_mul_left _ hb)
 have h₁:=hh a' w' z' p' R' L' l b κ hw' hL' hl' (by
  intro i
  refine(Nat.add_le_add_left (hk i) _).trans ?_
  rw[mul_comm 3,mul_assoc,←Nat.mul_add]
  exact Nat.mul_le_mul_left _ hb')
 refine⟨m,poleRank V D f₀ f₁ f₂ b (fun _=>0),poleRank W D f₀ f₁ f₂ b κ,hm,?_,h₁.2,?_⟩
 · simpa only[polePart_degree,Finset.sum_const_zero,zero_mul,add_zero] using h₀.2
 · exact jet_curtail (factorLin D) (factorOrd D) κ b (factor_pairwise D) (factorization hd hs)
    (factor_prime D) hz hn V W S f (stable_panel k _ _ _ _ _ _ _)
    (stable_panel k _ _ _ _ _ _ _) hS h₀.1 h₁.1 hf hH

end
end Aster71.Jet
end
end
section
set_option autoImplicit false
noncomputable section
namespace Aster71.Jet
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Contact Banner
open scoped Classical
variable{a w z p L l:ℕ}{k:Type} [Field k]
set_option maxHeartbeats 1050000
theorem bevel_cut(a w z p L:ℕ)(x:Expo):
  x∈Bevel.tiles a w z p L↔Cut a w z p w L x:=by
 rw[Bevel.tile,Contact.deg_eq,Contact.ord_eq]
 unfold Cut
 omega

theorem bevel_count(ha:w≤a)(hL:2*w≤L)(z p:ℕ):
  flatSize a w z p w L=Bevel.count a w z p L:=
 cut_count ha hL (bevel_cut a w z p L)

theorem bevel_poles(ha:w≤a)(hL:2*w≤L)(z p:ℕ):
  flatPoles a w z p w L=Bevel.poles a w z p L:=
 cut_poles ha hL (bevel_cut a w z p L)

theorem bevel_depth(ha:w≤a)(hL:2*w≤L)(z p:ℕ):
  flatDepth a w z p w L+Bevel.depth a w z p L =
  Bevel.degree a w z p L+flatIndex a w z p w L:=by
 unfold Bevel.degree
 simp only[Contact.deg_eq]
 exact cut_depth ha hL (bevel_cut a w z p L)

theorem shaped_eq_shelf(ha:w≤a)(hL:2*w≤L)(z p l:ℕ):
  shaped k (rowPairs w z p w) (rowA a) (rowL L) (rowW w) l =
   Bevel.shelf k l a w z p L:=by
 ext P
 rw[mem_shaped,Bevel.in_shelf]
 constructor
 · intro h
   constructor
   · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi=> ?_
     by_contra he
     obtain⟨x,hx⟩:=MvPolynomial.support_nonempty.mpr he
     exact(not_le.mpr hi) (h i x hx).2.2.2.2
   · intro i
     refine Bevel.member.mpr fun x hx=> ?_
     obtain⟨hq,hA,hB,hw,_⟩:=h i x hx
     exact(bevel_cut _ _ _ _ _ x).mpr ((row_cut_iff ha hL x).mpr ⟨hq,hA,hB,hw⟩)
 · rintro ⟨hl,h⟩ i x hx
   obtain⟨hq,hA,hB,hw⟩:=(row_cut_iff ha hL x).mp
    ((bevel_cut _ _ _ _ _ x).mp (Bevel.member.mp (h i) x hx))
   refine⟨hq,hA,hB,hw,?_⟩
   by_contra hi
   have he:=Polynomial.natDegree_le_iff_coeff_eq_zero.mp hl _ (not_le.mp hi)
   exact(MvPolynomial.support_nonempty.mp ⟨x,hx⟩) he

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Finset Module Contact Banner
open scoped Classical
variable{k:Type} [Field k]
local notation "LC" => Polynomial.C (R:=Form k)
variable{D f₀ f₁ f₂:Polynomial k}{u b:ℕ}{H:Form k}
variable{a w z p L a' w' z' p' L' l:ℕ}
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
theorem panel_shelf(hw:2*w≤a)(hL:2*w≤L)(z p l:ℕ):
  panel k a w z p w L l=Bevel.shelf k l a w z p L:=
 shaped_eq_shelf (by omega) hL z p l

theorem store_bound(hd:D≠0)(hs:D.Splits)(hc:∀i,(factorOrd D i:k)≠0)
  (κ:factorSet D→ℕ)(hk:∀i,κ i≤factorOrd D i*u)
  (hz:∀i,co (factorLin D i)^κ i∣psi D f₀ f₁ f₂ (LC H))
  (hn:∀i, ¬ co (factorLin D i)^(κ i+1)∣psi D f₀ f₁ f₂ (LC H))
  (S:Submodule k (Labels k))(f:Labels k →ₗ[k] Labels k)(hS:panelFinite S)
  (hw:2*w≤a)(hL:2*w≤L)(hl:a≤l)(hb:3*a≤b)
  (hw':2*w'≤a')(hL':2*w'≤L')(hb':3*a'+u≤b)
  (ha:a'≤a)(hww:w'≤w)(hzz:z'≤z)(hp:p'≤p)(hll:L'≤L)(hgap:L'-a'≤L-a)
  (hf:∀x∈S,f x∈Bevel.shelf k l a w z p L)
  (hH:∀x∈Bevel.shelf k l a' w' z' p' L',LC H*x∈Bevel.shelf k l a w z p L):
  ∃t s:ℕ,
   t+D.natDegree*((l+1)*Bevel.degree a w z p L)+D.natDegree*first a w z p w L l+
    D.natDegree*((l+1)*(b*Bevel.count a' w' z' p' L'+Bevel.depth a' w' z' p' L')+Bevel.poles a' w' z' p' L') ≤
   s+D.natDegree*((l+1)*Bevel.degree a' w' z' p' L')+D.natDegree*first a' w' z' p' w' L' l+
    (l+1)*(polePart D κ).natDegree*Bevel.count a' w' z' p' L'+
    D.natDegree*((l+1)*(b*Bevel.count a w z p L+Bevel.depth a w z p L)+Bevel.poles a w z p L) ∧
   finrank k S+s≤t+finrank k (@curtail k _ (Labels k) _ _ (atPole D f₀ f₁ f₂ b)
    (Bevel.shelf k l a' w' z' p' L') S (LinearMap.mulLeft k (LC H)) f):=by
 have hf₀:=panel_shelf (k:=k) hw hL z p l
 have hf₁:=panel_shelf (k:=k) hw' hL' z' p' l
 obtain⟨m,t,s,hm,ht,hs,hr⟩:=panels_curtail (z:=z) (p:=p) (R:=w)
  (z':=z') (p':=p') (R':=w') hd hs hc κ hk hz hn S f hS
  hw hL hl hb hw' hL' (ha.trans hl) hb'
  (by rw[hf₀];exact hf) (by rw[hf₁,hf₀];exact hH)
 have hp₀:w≤a:=by omega
 have hp₁:w'≤a':=by omega
 rw[bevel_count hp₀ hL z p,bevel_poles hp₀ hL z p] at ht
 rw[bevel_count hp₁ hL' z' p',bevel_poles hp₁ hL' z' p'] at hs
 rw[hf₁] at hr
 exact⟨t,s,pole_subtract ht hs hm (flatP1_mono ha hww hzz hp hww hll hgap hp₁)
  (index_eq hw hl) (index_eq hw' (ha.trans hl)) (bevel_depth hp₀ hL z p)
  (bevel_depth hp₁ hL' z' p'),hr⟩
end
section
def credit(l a w z p L₀:ℕ):=first a w z p w L₀ l
def debit(l a w z p L₀ t₀ r₀ L₁ b u e:ℕ):=
 credit l (a-b) (w-u) (z-t₀) (p-r₀) (L₀-L₁) +
 offset (l+1) u e (Bevel.count a w z p L₀) (Bevel.count (a-b) (w-u) (z-t₀) (p-r₀) (L₀-L₁))
theorem count_mono(a w z p L₀ t₀ r₀ L₁ b u:ℕ):
  Bevel.count (a-b) (w-u) (z-t₀) (p-r₀) (L₀-L₁)≤Bevel.count a w z p L₀:=by
 apply Finset.card_le_card
 intro x hx
 obtain⟨h₁,h₂,h₃,h₄,h₅⟩:=Bevel.tile.mp hx
 exact Bevel.tile.mpr ⟨h₁.trans (Nat.sub_le _ _),h₂.trans (Nat.sub_le _ _),
  h₃.trans (Nat.sub_le _ _),h₄.trans (Nat.sub_le _ _),h₅.trans (Nat.sub_le _ _)⟩
end
end Aster71.Jet
end
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Bevel
variable{χ:Vault}{ξ:ℕ}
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
section
variable{A:Axis k}{f₀ f₁ f₂:Polynomial k}
structure JetPlan(χ:Vault) (ξ b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c:ℕ):Prop where
 meter:VaultSlide χ ξ b u a w z q₀ L₀ t₀ r₀ L₁ m e δ L h
 labels:a≤l
 wide:2*w≤a
 root:2*w≤L₀
 smallWide:2*(w-u)≤a-b
 rest:2*(w-u)≤L₀-L₁
 diff:L₀-L₁-(a-b)≤L₀-a
 whole:L+131071*(a-b)≤limitAt (131071+h) L m e
 extra:debitC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) h δ c +
   h*Jet.debit l a w z q₀ L₀ t₀ r₀ L₁ b u e <
  creditC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) L h +
   h*Jet.credit l a w z q₀ L₀

theorem jet_columns{L B:ℕ}(hn:L+131071*(a-b)≤n)(hB:a≤B)
  (w z q₀ L₀ h e κ:ℕ):
  (n+e*κ+h*B)*count (a-b) w z q₀ L₀ =
   volume (a-b) w z q₀ L₀ (131071+h) (n+e*κ+h*B-L)+(131071+h)*degree (a-b) w z q₀ L₀+
   L*count (a-b) w z q₀ L₀:=by
 have he:(131071+h)*(a-b)≤n+e*κ+h*B-L:=by
  rw[add_mul]
  have:=Nat.mul_le_mul_left h ((Nat.sub_le a b).trans hB)
  omega
 rw[←linear_exactC he,←add_mul,Nat.sub_add_cancel (by omega)]

variable[Fintype ι][CharP k 2130706433]

theorem jet_archive(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hs:D.Splits)(hq:D.natDegree<2130706433)
  (ht:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (bal:χ.paid μ)
  (hM:JetPlan χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
  (A:Axis k)(f₀ f₁ f₂:Polynomial k):
  ∃(K:Polynomial k) (V:Submodule k (Labels k)) (N:ℕ),
   K≠0∧K∣D^Raw.index H∧Jet.co K∣Jet.psi D f₀ f₁ f₂ (LC H) ∧
   N=limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e +
    D.natDegree*(4*a+Raw.index H)+e*K.natDegree ∧
   (∀T∈V,Jet.Passes pin msg (fun i=>payAt m e ξ (μ i)) H D f₀ f₁ f₂ A l (4*a+Raw.index H) T) ∧
   V≤Banner.palette l (stock k a w z q₀ L₀ (131071+D.natDegree) N) ∧
   (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁)
    (131071+D.natDegree) (N-altitude (131071+D.natDegree) H)<finrank k V:=by
 have hd:D≠0:=Polynomial.ne_zero_of_natDegree_gt hD
 obtain⟨κ,hκ,hz,hn⟩:=Jet.kappa_atom hd f₀ f₁ f₂ hh
 let K:=Jet.polePart D κ
 let h:=D.natDegree
 let L:=altitude (131071+h) H
 let b:=H.totalDegree
 let u:=Raw.index H
 let B:=4*a+u
 let n:=limitAt (131071+h) L m e
 let N:=n+e*K.natDegree+h*B
 let W:=shelf k l (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)
 let T:=reserveC pin msg (fun i=>payAt m e ξ (μ i)) H a w z q₀ L₀ (131071+h) N
 let V:= @curtail k _ (Labels k) _ _ (Jet.atPole D f₀ f₁ f₂ B) W
  (Banner.palette l T) (LinearMap.mulLeft k (LC H)) (A.swap l)
 have ht':V≤Banner.palette l T:=fun _ hv=>
  ((@in_curtail k _ (Labels k) _ _ (Jet.atPole D f₀ f₁ f₂ B) W
   (Banner.palette l T) (LinearMap.mulLeft k (LC H)) (A.swap l) _).mp hv).1
 refine⟨K,V,N,Jet.polePart_ne D κ,Jet.polePart_dvd hκ,Jet.polePart_psi hz,?_,?_,?_,?_⟩
 · exact add_right_comm n _ _
 · exact Jet.passes_curtail (A:=A) (a:=a) (w:=w) (d:=131071+h) (n:=N) (W:=W) (S:=Banner.palette l T)
    D f₀ f₁ f₂ B (fun P hP=>(in_shelf.mp hP).1)
    (palette_mono le_rfl (fun F hF=>⟨stock_full hF.1,hF.2⟩))
 · exact ht'.trans (palette_mono le_rfl reserve_leC)
 have h₁:=linear_lowerC a w z q₀ L₀ (131071+h) N
 have h₂:=jet_columns hM.whole (B:=B) (by unfold B;omega)
  (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) h e K.natDegree
 have h₅:=reserve_vault hM.meter bal ht hh hf hc (131071+h) N
 have hcap:=hM.meter
 obtain⟨t,s,h₃,h₆⟩:=Jet.store_bound (b:=B) (z:=z) (p:=q₀) (z':=z-t₀) (p':=q₀-r₀)
  hd hs (Jet.factorOrd_cast hd hs hq) κ hκ hz hn (Banner.palette l T) (A.swap l)
  (palette_finite (l:=l) (V:=T)) hM.wide hM.root hM.labels (by unfold B;omega)
  hM.smallWide hM.rest (by unfold B u;omega)
  (Nat.sub_le ..) (Nat.sub_le ..) (Nat.sub_le ..) (Nat.sub_le ..) (Nat.sub_le ..) hM.diff
  (fun P hP=>stable_axis A P (palette_mono le_rfl (reserve_leC.trans stock_le) hP))
  (fun P hP=>stretchC ht hcap.size hcap.width hcap.cap hcap.joint hcap.sloped hP)
 rw[palette_dim] at h₆
 have hbound:K.natDegree≤u*h:=by
  rw[mul_comm]
  exact Jet.polePart_bound hd hκ
 have hg:=hM.extra
 rw[Jet.debit,Nat.mul_add, ←Nat.add_assoc] at hg
 exact Jet.paid (l+1) B n L h δ c u e K.natDegree _ _ t s _ (finrank k V)
  (count a w z q₀ L₀) (count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
  (degree a w z q₀ L₀) (degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
  (depth a w z q₀ L₀) (depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
  (poles a w z q₀ L₀) (poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
  (Jet.credit l a w z q₀ L₀) (Jet.credit l (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
  (Jet.count_mono ..) hbound h₁ h₂ h₃ h₅ h₆ hg

end
section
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
theorem jet_full_vault(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hsplit:D.Splits)(hq:D.natDegree<2130706433)
  (A:Axis k)(f₀ f₁ f₂:Polynomial k)
  (hZ:Clipped.endWeight H≤t₀)(hz₀:w-Raw.index H≤z-t₀)(hQ:topPair H≤r₀)(hp₀:w-Raw.index H≤q₀-r₀)(hS:topSlope H≤L₁)
  (hs:topSlope H=L₁∨a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (bal:χ.paid μ)
  (hφ:principal φ (toE H))
  (hM:JetPlan χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   increment a w H.totalDegree (Raw.index H) (width (toE H)) t*bdr t≤c):
  ∃(K:Polynomial k) (V:Submodule k (Labels k)) (N:ℕ),
   K≠0∧K∣D^Raw.index H∧Jet.co K∣Jet.psi D f₀ f₁ f₂ (Polynomial.C H) ∧
   N=limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e +
    D.natDegree*(4*a+Raw.index H)+e*K.natDegree ∧
   (∀T∈V,Jet.Passes pin msg (fun i=>payAt m e ξ (μ i)) H D f₀ f₁ f₂ A l (4*a+Raw.index H) T) ∧
   ∃t≤w,∃y∈fleet E (project k φ) (Banner.layer V H l a w (131071+D.natDegree) N (bdr t)),y∈roof φ l a w (t+1)∧y≠0:=by
 have hh':=joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧Clipped.endWeight H≤t₀∧topPair H≤r₀∧topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ,hQ,hS⟩)
 obtain⟨K,V,N,hn,hK,hJ,hN,htV,hv,h₁⟩:=jet_archive hh hD hsplit hq hh' hf hc bal hM A f₀ f₁ f₂
 letI:Module.Finite k V:=Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k) hv
 refine⟨K,V,N,hn,hK,hJ,hN,htV,?_⟩
 have hr (t:ℕ):=roof_increment hφ (base_ne hh.prime.ne_zero)
  ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width) l t
 simp_rw [base_degree,base_index] at hr
 exact sieveC (project_faithful hφ hh) (Or.inr hz₀) (Or.inr hp₀) hs hv
  (roof_start φ l a w) (roof_mono φ l a w)
  (fun _=>roof_finite) (fun t _=>hr t)
  (fun P hP=>project_cap φ (shelf_full (palette_mono le_rfl stock_le (hv hP)))) ht h₁

end
end Aster71.Bevel
end
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.SlopeTrim
open Aster71.Contact Aster71.Bevel Aster71.Banner MvPolynomial Finset Module
open Layers Raw Census Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a w z q₀ l L₀ L₁ Lmax:ℕ}
variable{E L:Type} [Field E][Field L][Algebra E L]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 {φ:MvPolynomial Coord E →ₐ[E] L}{P:Labels k}{ω:Coord→ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "AB" => FrameBounds.mk a w z q₀ Lmax
variable{F H R:Form k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{π:Labels k →ₗ[k] Labels k}
 {χ:Vault}{ξ t₀ r₀ m e δ c:ℕ}{bdr:ℕ→ℕ}
variable[Fintype ι][CharP k 2130706433]
theorem jet_weighted_vault(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hsplit:D.Splits)(hq:D.natDegree<2130706433)
  (A:Axis k)(f₀ f₁ f₂:Polynomial k)
  (hZ:Clipped.endWeight H≤t₀)(hz₀:Clipped.endWeight H=t₀∨w-Raw.index H≤z-t₀)(hQ:topPair H≤r₀)
  (hp₀:topPair H=r₀∨w-Raw.index H≤q₀-r₀)(hS:topSlope H=L₁)
  (hL:L₀≤Lmax)(hω:∀x:Shape,Finsupp.weight ω x≤ord x)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (bal:χ.paid μ)
  (hφ:principal φ (toE H))
  (hM:JetPlan χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
  (ht: ∑t∈range (w+1),
   increment AB (FrameBounds.residual AB (toE H)) ω (weightedTotalDegree ω (toE H)) t*bdr t≤c):
  ∃(K:Polynomial k) (V:Submodule k (Labels k)) (N:ℕ),
   K≠0∧K∣D^Raw.index H∧Jet.co K∣Jet.psi D f₀ f₁ f₂ (Polynomial.C H) ∧
   N=limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e +
    D.natDegree*(4*a+Raw.index H)+e*K.natDegree ∧
   (∀T∈V,Jet.Passes pin msg (fun i=>payAt m e ξ (μ i)) H D f₀ f₁ f₂ A l (4*a+Raw.index H) T) ∧
   ∃t≤w,∃y∈fleet E (project k φ) (Banner.layer V H l a w (131071+D.natDegree) N (bdr t)),y∈roof φ l AB ω (t+1)∧y≠0:=by
 have hh':=joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
  Raw.index H≤Raw.index H∧Clipped.endWeight H≤t₀∧topPair H≤r₀∧topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ,hQ,hS.le⟩)
 obtain⟨K,V,N,hn,hK,hJ,hN,htV,hv,h₁⟩:=jet_archive hh hD hsplit hq hh' hf hc bal hM A f₀ f₁ f₂
 letI:Module.Finite k V:=Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k) hv
 refine⟨K,V,N,hn,hK,hJ,hN,htV,?_⟩
 have hf₀:FrameBounds.allows AB (toE H):=by
  unfold FrameBounds.allows
  dsimp only
  rw[base_degree,base_index,DoubleCut.base_top,base_pair,base_slope,hS]
  exact⟨hM.meter.size,hM.meter.width,hZ.trans hM.meter.cap,hQ.trans hM.meter.joint,hM.meter.sloped.trans hL⟩
 have hr (t:ℕ):=roof_increment hφ (base_ne hh.prime.ne_zero) hf₀ l t (ω:=ω)
 exact sieveC (project_faithful hφ hh) hz₀ hp₀ (Or.inl hS) hv
  (roof_start φ l AB ω) (roof_mono φ l AB ω)
  (fun _=>roof_finite) (fun t _=>hr t)
  (fun P hP=>project_slope (palette_mono le_rfl stock_le (hv hP)) hL hω) ht h₁

end Aster71.SlopeTrim
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.TallJetTilt
open Contact Swell Biv
variable{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
variable{L₀ L₁ t₀ δ R δ₀ δ₁ k i' h' k' N:ℕ}
def GoodB(b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:ℕ):=
 let n:=limitAt (131071+h) L m e
 debitC l a w z q₀ L₀ t₀ r₀ L₁ b u n h δ c+h*Jet.debit l a w z q₀ L₀ t₀ r₀ L₁ b u e<creditC l a w z q₀ L₀ t₀ r₀ L₁ b u n L h+h*Jet.credit l a w z q₀ L₀

theorem heightDown{K:ℕ}(ha:allowed (131071+K) j m e)(hn:K≤h)(hl:L≤j)(hh:h≤1091):
  allowed (131071+h) L m e:=by
 have hx:=Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-(131071+K) by omega)
 exact⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩

theorem moveWithHeight(hp:0<p+q)
  (hj:OnLine p q i j k)(hh:OnLine p q i' h' k')
  (hm:OnLine p q δ₀ δ δ₁)
  (hi:allowed (131071+i') i m e)(hd:allowed (131071+h') j m e)
  (hk:allowed (131071+k') k m e)
  (h₀:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ₀ c i i')(h₁:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ₁ c k k'):
  GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j h':=by
 have ht:=hj.limits ((OnLine.fixed p q 131071).add hh) hi hd hk
 have hr:=((((((ht.right (Bevel.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))).add
  (OnLine.fixed p q (131071*Bevel.degree a w z q₀ L₀))).add (hh.right (Bevel.depth a w z q₀ L₀))).add
  (hm.scale 262144)).add (OnLine.fixed p q c)).scale (l+1)).add
  (hh.right (Bevel.poles a w z q₀ L₀))
 have hs:=(((((ht.right (Bevel.count a w z q₀ L₀)).add (hj.right (Bevel.count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
  (OnLine.fixed p q (131071*Bevel.degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).add
  (hh.right (Bevel.depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))).scale (l+1)).add (hh.right (Bevel.poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)))
 have hd₁:=hr.add (hh.right (Jet.debit l a w z q₀ L₀ t₀ r₀ L₁ b u e))
 have hc₁:=hs.add (hh.right (Jet.credit l a w z q₀ L₀))
 exact hd₁.below.strict hc₁ hp h₀ h₁

/-- The left endpoint moves with the minimum available height N. -/
theorem tilt_line_from(hn:N≤h)(hh:h≤1091)(hline:OnLine p q N h 1091)
  (hi:i≤(131071+N)*b∨132162*b≤ i):
  OnLine p q (max i ((131071+N)*b)) (max i ((131071+h)*b)) (max i (132162*b)):=by
 rcases hi with hi | hi
 · have hl:=hi.trans (Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071))
   have hu:=hl.trans (Nat.mul_le_mul_right b (show 131071+h≤132162 by omega))
   rw[max_eq_right hi,max_eq_right hl,max_eq_right hu]
   exact((OnLine.fixed p q 131071).add hline).right b
 · have hx:=(Nat.mul_le_mul_right b (show 131071+h≤132162 by omega)).trans hi
   have hy:=(Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hx
   rw[max_eq_left hy,max_eq_left hx,max_eq_left hi]
   exact OnLine.fixed ..

theorem changing_from(hn:N≤h)(hs:allowed (131071+N) j m e)
  (hi:i≤(131071+N)*b∨132162*b≤ i)(hj:max i (132162*b)≤j)
  (h₀:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(1091-N)*R) c (max i ((131071+N)*b)) N)(h₁:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132162*b)) 1091)
  (h₂:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(1091-N)*R) c j N)(h₃:GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 1091)
  (hh:h≤1091)(hl:i≤L)(hr:L≤j)(hd:(131071+h)*b≤L):
  GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e (δ+(1091-h)*R) c L h:=by
 obtain⟨p,q,hp,hq⟩:=weights hn hh
 have hx₀:OnLine p q (δ+(1091-N)*R) (δ+(1091-h)*R) δ:=by
  have hw:=((OnLine.fixed p q 1091).sub hq (hn.trans hh) hh le_rfl).right R
  simpa only[Nat.sub_zero,Nat.sub_self,zero_mul,add_zero] using (OnLine.fixed p q δ).add hw
 have hleft:=(max_le hl ((Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hd)).trans hr
 have hh₀:=(max_le hl hd)
 have hx:=heightDown hs hn (hh₀.trans hr) hh
 have hy:=heightDown hs hn le_rfl hh
 have hA:=moveWithHeight hp (tilt_line_from hn hh hq hi) hq hx₀
  (heightDown hs le_rfl hleft (hn.trans hh)) hx
  (heightDown hs (hn.trans hh) hj le_rfl) h₀ h₁
 have hB:=moveWithHeight hp (OnLine.fixed p q j) hq hx₀
  (heightDown hs le_rfl le_rfl (hn.trans hh)) hy
  (heightDown hs (hn.trans hh) le_rfl le_rfl) h₂ h₃
 obtain⟨r,s,hp,hr'⟩:=weights hh₀ hr
 exact moveWithHeight hp hr' (OnLine.fixed r s h) (OnLine.fixed ..) hx (heightDown hs hn hr hh) hy hA hB

def cornerB(b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:ℕ):=
 let n:=limitAt (131071+h) L m e
 decide ((l+1)*(n*valueCount (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+131071*valueDegree a w z q₀ L₀+h*valueDepth a w z q₀ L₀+262144*δ+c)
  +h*valuePoles a w z q₀ L₀+h*(Jet.quickFirst (a-b) (w-u) (z-t₀) (q₀-r₀) (w-u) (L₀-L₁) l+
    Jet.offset (l+1) u e (valueCount a w z q₀ L₀) (valueCount (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))) <
  (l+1)*(n*valueCount a w z q₀ L₀+L*valueCount (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+131071*valueDegree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+
   h*valueDepth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))+h*valuePoles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)+h*Jet.quickFirst a w z q₀ w L₀ l)


theorem corner_soundB(ha:Model a w z q₀)(ht:Model (a-b) (w-u) (z-t₀) (q₀-r₀))
  (h₁:Fit a w z q₀ (a+w-L₀))
  (h₂:Fit (a-b) (w-u) (z-t₀) (q₀-r₀) (a-b+(w-u)-(L₀-L₁)))
  (h₃:Jet.WindowFits a w z q₀ w L₀ l)
  (h₄:Jet.WindowFits (a-b) (w-u) (z-t₀) (q₀-r₀) (w-u) (L₀-L₁) l)
  (hc:cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h=true):
  GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h:=by
 unfold GoodB
 dsimp only[debitC,creditC,Jet.debit,Jet.credit]
 rw[Jet.first_quick h₃,Jet.first_quick h₄]
 rw[←valueCount_eq h₁ ha,←valueCount_eq h₂ ht,←valueDegree_eq h₁ ha,
  ←valueDegree_eq h₂ ht,←valueDepth_eq h₁ ha,←valueDepth_eq h₂ ht,
  ←valuePoles_eq h₁ ha,←valuePoles_eq h₂ ht]
 exact of_decide_eq_true hc


def checkFit(a w z p L l:ℕ):=
 decide (2*w≤a∧a≤l∧2*(a+w-L)≤w∧a+w-L≤2*z∧a+w-L≤p)
theorem fit_sound(h:checkFit a w z p L l=true):
  Jet.WindowFits a w z p w L l∧2*w≤L:=by
 rw[checkFit,decide_eq_true_eq] at h
 exact⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,by omega⟩,by omega⟩

end Aster71.Bevel.TallJetTilt
end
noncomputable section
namespace Aster71.Bevel
section
open Finset
variable{a b c d e h i j k l m n p q r s t u v w x y z R B G Z₀ L M C δ:ℕ}
def grantTallJet(M B C Z₀ h:ℕ):Vault:=⟨M,B,C-(1091-h)*Z₀⟩

theorem grantTallJet_paid{ι:Type} [Fintype ι]{μ:ι→ℕ}{J Q α:ℕ}
  (hq:Q≤(∑i,Vault.work M (μ i))+Vault.level M L+α*(1091-h))(hl:L≤J)
  (hc:262144*C≤B*(Q-Vault.level M J))(hz:B*α≤262144*Z₀):
  (grantTallJet M B C Z₀ h).paid μ:=by
 dsimp only[Vault.paid,grantTallJet]
 have hv:Vault.level M L≤Vault.level M J:=by
  unfold Vault.level
  split
  · omega
  split
  · dsimp only
    gcongr<;>omega
  split_ifs<;>(gcongr<;>omega)
 have he:=Nat.mul_le_mul_left B
  (show Q-Vault.level M J≤(∑i,Vault.work M (μ i))+α*(1091-h) by omega)
 have hh:=Nat.mul_le_mul_right (1091-h) hz
 rw[mul_add,←mul_assoc] at he
 rw[mul_assoc 262144,mul_comm Z₀] at hh
 rw[Nat.mul_sub]
 omega

theorem tallCheck_sound(h₀:vaultCheck b u a w z p t r G y m e δ M B C=true)
  (Z₀ L h:ℕ):
  VaultSlide (grantTallJet M B C Z₀ h) 0 b u a w z p (a+w-y) t r (b+G) m e (δ+(1091-h)*Z₀) L h:=by
 simp only[vaultCheck,Bool.and_eq_true,decide_eq_true_eq] at h₀
 obtain⟨⟨⟨ha,hw,hz,hp,hl⟩,hot⟩,hs⟩:=h₀
 refine⟨by simp,ha,hw,hz,hp,hl,hotTest_sound hot,fun j hj=> ?_⟩
 have hh:=Tests.checked hs (Nat.lt_succ_of_le hj)
 simp only[Bool.and_eq_true,decide_eq_true_eq] at hh
 obtain⟨⟨hU,hB⟩,hf⟩:=hh
 obtain⟨U,hu,hc⟩:=feeAt_sound ha hw hf
 refine⟨U,hU.trans hu,?_⟩
 dsimp only[grantTallJet]
 omega
end
section
open Contact Swell Biv Finset
variable{a b c d e f g h i j l m n p q r s t u v w y z L:ℕ}{T:Stipend}
def Window.tallGuard(x:Window)(T:Stipend)(b a d:ℕ):=
 let j:=x.upper
 let i:=x.lower
 let m:=x.level
 let e:=x.stride
 decide (d≤e∧(i=131071*b∨132162*b≤ i)∧max i (132162*b)≤j ∧
  e*(j+178305-(131071+981))+j+131071*(a-b)≤m*178305 ∧
  262144*x.rebate≤x.wage*(T.floorAt x.order-Vault.level x.order j) ∧
  x.wage*T.depthAt x.order≤262144*x.decay)
def Window.tallFund(x:Window)(h:ℕ):=
 grantTallJet x.order x.wage x.rebate x.decay h
def Window.tallBound(x:Window)(h:ℕ):=x.charge+(1091-h)*x.decay

theorem Window.tallLicensed{ι:Type} [Fintype ι]{μ:ι→ℕ}{x:Window}
  (hx:x.tallGuard T b a d=true)(hl:L≤x.upper)(ht:T.tallMet L h μ):
  (x.tallFund h).paid μ:=by
 simp only[tallGuard,decide_eq_true_eq] at hx
 exact grantTallJet_paid (ht x.order) hl hx.2.2.2.2.1 hx.2.2.2.2.2

def Window.tallBasic(x:Window)(T:Stipend)(b u g a w z p t r l d c:ℕ):=
 let L₀:=a+w-x.trim
 let L₁:=b+g
 let edge:=TallJetTilt.cornerB b u a w z p L₀ t r L₁ l x.level x.stride
 x.tallGuard T b a d &&
 (TallJetTilt.checkFit a w z p L₀ l && TallJetTilt.checkFit (a-b) (w-u) (z-t) (p-r) (L₀-L₁) l &&
  decide (L₀-L₁-(a-b)≤L₀-a)) &&
 ready a w z p L₀ && ready (a-b) (w-u) (z-t) (p-r) (L₀-L₁) &&
 edge (x.tallBound 981) c (max x.lower ((131071+981)*b)) 981 && edge x.charge c (max x.lower (132162*b)) 1091 &&
 edge (x.tallBound 981) c x.upper 981 && edge x.charge c x.upper 1091 &&
 vaultCheck b u a w z p t r g x.trim x.level x.stride x.charge x.order x.wage x.rebate

theorem Window.tallBasic_sound{x:Window}
  (hx:x.tallBasic T b u g a w z p t r l d c=true)
  (hn:981≤h)(hh:h≤1091)(hl:x.lower≤L)(hr:L≤x.upper)(hd:(131071+h)*b≤L):
  x.tallGuard T b a d=true∧d≤x.stride∧allowed (131071+h) L x.level x.stride ∧
  JetPlan (x.tallFund h) 0 b u L h l a w z p (a+w-x.trim) t r (b+g)
   x.level x.stride (x.tallBound h) c:=by
 simp only[tallBasic,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨⟨hx,⟨⟨hL,hL₀⟩,hL₁⟩⟩,hA⟩,hB⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 refine⟨hx,?_⟩
 simp only[tallGuard,decide_eq_true_eq] at hx
 obtain⟨he,hi,hj,hk,_⟩:=hx
 have ha:allowed (131071+981) x.upper x.level x.stride:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L x.level x.stride:=by
  have hv:=Nat.mul_le_mul_left x.stride (show L+178305-(131071+h)≤x.upper+178305-(131071+981) by omega)
  unfold limitAt
  omega
 obtain⟨hM,hF⟩:=ready_sound hA
 obtain⟨hN,hG⟩:=ready_sound hB
 have hi':x.lower≤(131071+981)*b∨132162*b≤x.lower:=by omega
 obtain⟨hX,hX'⟩:=TallJetTilt.fit_sound hL
 obtain⟨hY,hY'⟩:=TallJetTilt.fit_sound hL₀
 have hleft:=TallJetTilt.corner_soundB hM hN hF hG hX hY h₀
 exact⟨he,TallJetTilt.heightDown ha hn hr hh,tallCheck_sound hm _ _ _,hX.labels,hX.tall,hX',hY.tall,hY',hL₁,hw,
  TallJetTilt.changing_from (N:=981) (R:=x.decay) hn ha hi' hj hleft
   (TallJetTilt.corner_soundB hM hN hF hG hX hY h₁) (TallJetTilt.corner_soundB hM hN hF hG hX hY h₂) (TallJetTilt.corner_soundB hM hN hF hG hX hY h₃) hh hl hr hd⟩

end
end Aster71.Bevel
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Bevel.Tilt.Four.DoubleLift
open Contact Swell Biv
variable{a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L:ℕ}
variable{L₀ L₁ t₀ δ R δ₀ δ₁ k i' h' k' N:ℕ}
variable{J₀ J₁:ℕ}
def GoodB(b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c L h:ℕ):=
 let n:=limitAt (131071+h) L m e
 debitC l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u n h δ c<creditC l a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ b u n L h

theorem heightDown{K:ℕ}(ha:allowed (131071+K) j m e)(hn:K≤h)(hl:L≤j)(hh:h≤1091):
  allowed (131071+h) L m e:=by
 have hx:=Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-(131071+K) by omega)
 exact⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩

theorem moveWithHeight(hp:0<p+q)
  (hj:OnLine p q i j k)(hh:OnLine p q i' h' k')
  (hm:OnLine p q δ₀ δ δ₁)
  (hi:allowed (131071+i') i m e)(hd:allowed (131071+h') j m e)
  (hk:allowed (131071+k') k m e)
  (h₀:GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ₀ c i i')(h₁:GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ₁ c k k'):
  GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c j h':=by
 have ht:=hj.limits ((OnLine.fixed p q 131071).add hh) hi hd hk
 have hr:=((((((ht.right (Four.count (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁))).add
  (OnLine.fixed p q (131071*Four.degree a w z q₀ J₀ L₀))).add (hh.right (Four.depth a w z q₀ J₀ L₀))).add
  (hm.scale 262144)).add (OnLine.fixed p q c)).scale (l+1)).add
  (hh.right (Four.poles a w z q₀ J₀ L₀))
 have hs:=(((((ht.right (Four.count a w z q₀ J₀ L₀)).add (hj.right (Four.count (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)))).add
  (OnLine.fixed p q (131071*Four.degree (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)))).add
  (hh.right (Four.depth (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)))).scale (l+1)).add (hh.right (Four.poles (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁)))
 exact hr.below.strict hs hp h₀ h₁

/-- The left endpoint moves with the minimum available height N. -/
theorem tilt_line_from(hn:N≤h)(hh:h≤1091)(hline:OnLine p q N h 1091)
  (hi:i≤(131071+N)*b∨132162*b≤ i):
  OnLine p q (max i ((131071+N)*b)) (max i ((131071+h)*b)) (max i (132162*b)):=by
 rcases hi with hi | hi
 · have hl:=hi.trans (Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071))
   have hu:=hl.trans (Nat.mul_le_mul_right b (show 131071+h≤132162 by omega))
   rw[max_eq_right hi,max_eq_right hl,max_eq_right hu]
   exact((OnLine.fixed p q 131071).add hline).right b
 · have hx:=(Nat.mul_le_mul_right b (show 131071+h≤132162 by omega)).trans hi
   have hy:=(Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hx
   rw[max_eq_left hy,max_eq_left hx,max_eq_left hi]
   exact OnLine.fixed ..

theorem changing_from(hn:N≤h)(hs:allowed (131071+N) j m e)
  (hi:i≤(131071+N)*b∨132162*b≤ i)(hj:max i (132162*b)≤j)
  (h₀:GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+(1091-N)*R) c (max i ((131071+N)*b)) N)(h₁:GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c (max i (132162*b)) 1091)
  (h₂:GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+(1091-N)*R) c j N)(h₃:GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c j 1091)
  (hh:h≤1091)(hl:i≤L)(hr:L≤j)(hd:(131071+h)*b≤L):
  GoodB b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e (δ+(1091-h)*R) c L h:=by
 obtain⟨p,q,hp,hq⟩:=weights hn hh
 have hx₀:OnLine p q (δ+(1091-N)*R) (δ+(1091-h)*R) δ:=by
  have hw:=((OnLine.fixed p q 1091).sub hq (hn.trans hh) hh le_rfl).right R
  simpa only[Nat.sub_zero,Nat.sub_self,zero_mul,add_zero] using (OnLine.fixed p q δ).add hw
 have hleft:=(max_le hl ((Nat.mul_le_mul_right b (Nat.add_le_add_left hn 131071)).trans hd)).trans hr
 have hh₀:=(max_le hl hd)
 have hx:=heightDown hs hn (hh₀.trans hr) hh
 have hy:=heightDown hs hn le_rfl hh
 have hA:=moveWithHeight hp (tilt_line_from hn hh hq hi) hq hx₀
  (heightDown hs le_rfl hleft (hn.trans hh)) hx
  (heightDown hs (hn.trans hh) hj le_rfl) h₀ h₁
 have hB:=moveWithHeight hp (OnLine.fixed p q j) hq hx₀
  (heightDown hs le_rfl le_rfl (hn.trans hh)) hy
  (heightDown hs (hn.trans hh) le_rfl le_rfl) h₂ h₃
 obtain⟨r,s,hp,hr'⟩:=weights hh₀ hr
 exact moveWithHeight hp hr' (OnLine.fixed r s h) (OnLine.fixed ..) hx (heightDown hs hn hr hh) hy hA hB


variable{G g y M B C Z₀:ℕ}
theorem bars_sound(h₀:bars b u a w z p R r G y m e δ M B C=true)(Z₀ L h:ℕ):
  Sliding (grantTallJet M B C Z₀ h) 0 b u a w z p R (a+w-y) 2 r 4 (b+G) m e (δ+(1091-h)*Z₀) L h:=by
 rw[bars,Bool.and_eq_true,decide_eq_true_eq] at h₀
 obtain⟨⟨ha,hw,hz,hp,hR,hl⟩,hs⟩:=h₀
 refine⟨by simp,ha,hw,hz,hp,hR,hl,fun j hj=> ?_⟩
 have hh:=Tests.checked hs (Nat.lt_succ_of_le hj)
 simp only[barTest,Bool.and_eq_true,decide_eq_true_eq] at hh
 obtain⟨⟨⟨hA,hU,hθ,hm,hB⟩,ht⟩,hf⟩:=hh
 have hc:=fourthTest_sound (sampled ..) (sampled ..) hf
 refine⟨_,_,_,hA,hU,hθ,hm,hotTest_sound ht,?_⟩
 dsimp only[grantTallJet]
 omega
end Aster71.Bevel.Tilt.Four.DoubleLift
end
noncomputable section
namespace Aster71.Bevel
open Contact Swell Biv Finset
variable{a b c d e f g h i j l m n p q r s t u v w y z L R:ℕ}{T:Stipend}
def Window.doubleQuad(x:Window)(T:Stipend)(b u g a w z p R r l d c:ℕ):=
 let L₀:=a+w-x.trim
 let L₁:=b+g
 let edge:=Tilt.Four.cornerB b u a w z p R L₀ 2 r 4 L₁ l x.level x.stride
 x.tallGuard T b a d &&
 decide (a≤l∧a≤L₀∧a-b≤L₀-L₁) &&
 Tilt.Four.localOK a w z p R L₀ && Tilt.Four.localOK (a-b) (w-u) (z-2) (p-r) (R-4) (L₀-L₁) &&
 edge (x.tallBound 981) c (max x.lower ((131071+981)*b)) 981 && edge x.charge c (max x.lower (132162*b)) 1091 &&
 edge (x.tallBound 981) c x.upper 981 && edge x.charge c x.upper 1091 &&
 Tilt.Four.bars b u a w z p R r g x.trim x.level x.stride x.charge x.order x.wage x.rebate

theorem Window.doubleQuad_sound{x:Window}
  (hx:x.doubleQuad T b u g a w z p R r l d c=true)
  (hn:981≤h)(hh:h≤1091)(hl:x.lower≤L)(hr:L≤x.upper)(hd:(131071+h)*b≤L):
  x.tallGuard T b a d=true∧d≤x.stride∧allowed (131071+h) L x.level x.stride ∧
  Tilt.Four.Flexible (x.tallFund h) 0 b u L h l a w z p R (a+w-x.trim) 2 r 4 (b+g)
   x.level x.stride (x.tallBound h) c:=by
 simp only[doubleQuad,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨⟨⟨hx,hL,hL₀,hL₁⟩,hA⟩,hB⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 refine⟨hx,?_⟩
 simp only[tallGuard,decide_eq_true_eq] at hx
 obtain⟨he,hi,hj,hk,_⟩:=hx
 have ha:allowed (131071+981) x.upper x.level x.stride:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L x.level x.stride:=by
  have hv:=Nat.mul_le_mul_left x.stride (show L+178305-(131071+h)≤x.upper+178305-(131071+981) by omega)
  unfold limitAt
  omega
 have hi':x.lower≤(131071+981)*b∨132162*b≤x.lower:=by omega
 have hleft:=Tilt.Four.corner_soundB hA hB h₀
 exact⟨he,Tilt.Four.DoubleLift.heightDown ha hn hr hh,Tilt.Four.DoubleLift.bars_sound hm _ _ _,hL,hL₀,hL₁,hw,
  Tilt.Four.DoubleLift.changing_from (N:=981) (R:=x.decay) hn ha hi' hj hleft
   (Tilt.Four.corner_soundB hA hB h₁) (Tilt.Four.corner_soundB hA hB h₂) (Tilt.Four.corner_soundB hA hB h₃) hh hl hr hd⟩

end Aster71.Bevel
end
end
