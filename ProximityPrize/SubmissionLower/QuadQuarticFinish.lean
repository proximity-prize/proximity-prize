import ProximityPrize.SubmissionLower.QuadFormalImage
import ProximityPrize.SubmissionLower.QuadConjugatePacket
import Mathlib.Algebra.Polynomial.Roots
import ProximityPrize.SubmissionLower.QuadQuarticCommon
import ProximityPrize.SubmissionLower.QuadVerticalFront
import ProximityPrize.SubmissionLower.QuadMoveTop
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.QuadTaylor.FormalFlow.Line
set_option backward.isDefEq.respectTransparency false
open MvPolynomial
section
variable{k:Type} [Field k]
local notation "Pc" => Polynomial.C
local notation "Px" => Polynomial.X
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000
def atZ(z:k):Form k →+* Form k:=
 eval₂Hom C ![X 0,X 1,X 2,C z]

@[simp] theorem atZ_X (z:k) (i:Fin 4):
  atZ z (X i)= ![X 0,X 1,X 2,C z] i:=by simp[atZ]
@[simp] theorem atZ_C (z c:k):atZ z (C c)=C c:=by simp[atZ]

theorem twice(z w:k)(F:Form k):atZ z (atZ w F)=atZ w F:=by
 suffices (atZ z).comp (atZ w)=atZ w from DFunLike.congr_fun this F
 ext i
 · simp
 · fin_cases i<;>simp

theorem freeze_diff(z:k)(F:Form k)(i:Fin 4)(hi:i≠3):
  atZ z (pderiv i F)=pderiv i (atZ z F):=by
 have hX (j:Fin 4):atZ z (pderiv i (X j))=pderiv i (atZ z (X j)):=by
  fin_cases i<;>fin_cases j<;>simp_all[pderiv_X,Pi.single_apply]
 induction F using MvPolynomial.induction_on with
 | C c=>simp
 | add p q hp hq=>simp only[map_add,hp,hq]
 | mul_X p j hp=>simp only[pderiv_mul,map_add,map_mul,hp,hX]

theorem atZ_degree(z:k)(F:Form k):degreeOf 1 (atZ z F)≤degreeOf 1 F:=by
 conv_lhs=>rw[F.as_sum,map_sum]
 refine(degreeOf_sum_le ..).trans (Finset.sup_le fun d hd=> ?_)
 rw[atZ,eval₂Hom_monomial,Finsupp.prod_pow,Fin.prod_univ_four]
 simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Matrix.head_cons]
 refine(degreeOf_mul_le ..).trans ?_
 have h:=le_degreeOf_of_mem_support 1 hd
 have hw:=degreeOf_mul_le (1:Fin 4) ((X 0:Form k)^d 0) (X 1^d 1)
 have h0:=degreeOf_pow_le (1:Fin 4) (X 0:Form k) (d 0)
 have h1:=degreeOf_pow_le (1:Fin 4) (X 1:Form k) (d 1)
 have h2:=degreeOf_pow_le (1:Fin 4) (X 2:Form k) (d 2)
 have h3:=degreeOf_pow_le (1:Fin 4) (C z:Form k) (d 3)
 refine le_trans (Nat.add_le_add le_rfl (degreeOf_mul_le ..)) ?_
 refine le_trans (Nat.add_le_add le_rfl (Nat.add_le_add (degreeOf_mul_le ..) le_rfl)) ?_
 simp[degreeOf_X] at h0 h2 h3 ⊢
 simp only[degreeOf_X,if_pos rfl,if_true,mul_one,one_mul] at h1
 omega

def liftX:Polynomial k →+* Form k:=Polynomial.eval₂RingHom C (X 0)
def offset (g:Polynomial k):Form k:=X 1-liftX g
def chart(g:Polynomial k):Form k →+* Polynomial (Polynomial k):=
 eval₂Hom (Polynomial.C.comp Pc) ![Pc Px,Pc g,Px,0]

theorem lift_diff(g:Polynomial k):
  pderiv 1 (liftX g)=0∧pderiv 2 (liftX g)=0 ∧
  pderiv 0 (liftX g)=liftX g.derivative:=by
 have hc (a:k):liftX (Pc a)=C a:=by simp[liftX]
 have hx:liftX (Px:Polynomial k)=X 0:=by simp[liftX]
 induction g using Polynomial.induction_on' with
 | add a b ha hb=>simp[ha,hb]
 | monomial n a=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial]
  simp[pderiv_mul,pderiv_pow,hc,hx,Polynomial.derivative_pow,pderiv_X]
 <;>ring

theorem offset_ne(g:Polynomial k):offset g≠0:=by
 intro h
 have hh:=congrArg (pderiv 1) h
 simp[offset,(lift_diff g).1] at hh

theorem chart_lift(g f:Polynomial k):chart g (liftX f)=Pc f:=by
 suffices (chart g).comp liftX=Pc from DFunLike.congr_fun this f
 ext c<;>simp[chart,liftX]

theorem chart_offset(g:Polynomial k):chart g (offset g)=0:=by
 rw[offset,map_sub,chart_lift]
 simp[chart]

theorem chart_sample(g v:Polynomial k)(z:k)(F:Form k):
  (chart g (atZ z F)).eval v=eval₂Hom Pc ![Px,g,v,Pc z] F:=by
 suffices (Polynomial.evalRingHom v).comp ((chart g).comp (atZ z)) =
   eval₂Hom Pc ![Px,g,v,Pc z] from DFunLike.congr_fun this F
 ext i
 · simp[chart]
 · fin_cases i<;>simp[chart]

theorem chart_kernel(g:Polynomial k)(F:Form k)(hz:chart g F=0):
  offset g∣atZ 0 F:=by
 let ψ:Polynomial (Polynomial k) →+* Form k:=Polynomial.eval₂RingHom liftX (X 2)
 have hX (j:Fin 4):offset g∣atZ 0 (X j)-ψ (chart g (X j)):=by
  have e:ψ (Pc g)=liftX g:=by simp[ψ]
  fin_cases j
  · simp[ψ,chart,liftX]
  · simp[ψ,chart,offset]
  · simp[ψ,chart]
  · simp[ψ,chart]
 have aux (T:Form k):offset g∣atZ 0 T-ψ (chart g T):=by
  induction T using MvPolynomial.induction_on with
  | C c=>simp[ψ,chart,liftX]
  | add p q hp hq=>
   rw[map_add,map_add,map_add,add_sub_add_comm]
   exact dvd_add hp hq
  | mul_X p i hp=>
   rw[map_mul,map_mul,map_mul]
   convert dvd_add (dvd_mul_of_dvd_right (hX i) (atZ 0 p))
    (dvd_mul_of_dvd_left hp (ψ (chart g (X i)))) using 1
   ring
 simpa[hz] using aux F


theorem flow_mul(P Q A B:Form k):flow P Q (A*B) =
  flow P Q A*B+A*flow P Q B:=by
 simp only[flow,pderiv_mul];ring

theorem flow_succ(P Q A:Form k)(n:ℕ):
  flow P Q (A^(n+1))= ↑(n+1:ℕ)*A^n*flow P Q A:=by
 simp only[flow,pderiv_pow,Nat.add_sub_cancel];ring

theorem chart_direction(P Q:Form k)(g:Polynomial k):
  chart g (flow P Q (offset g))=chart g Q*(Px-Pc g.derivative):=by
 obtain⟨h1,h2,h0⟩:=lift_diff g
 simp only[flow,offset,map_sub,h1,h2,h0,pderiv_X_self,pderiv_X_of_ne (by decide:(1:Fin 4)≠0),
  pderiv_X_of_ne (by decide:(1:Fin 4)≠2),map_mul,map_add,map_zero,map_one,chart_lift]
 have hv:chart g (X 2)=Px:=by simp[chart]
 rw[hv];ring

end
section
variable{k:Type} [Field k]{P Q R S:Form k}
 {H:MvPolynomial (Fin 4) (Polynomial k)}
set_option maxHeartbeats 4800000
set_option maxRecDepth 24000
def speed(P Q:Form k):=Q*flow P Q P-P*flow P Q Q

theorem freeze_speed(z:k)(P Q:Form k):
  atZ z (Ray.chartJetFull P Q)=speed (atZ z P) (atZ z Q):=by
 have hX:atZ z (X 2)=X 2:=by simp
 simp only[Ray.chartJetFull,Ray.chartJet,Rank.side,speed,flow,map_mul,map_sub,map_add,map_pow,
  freeze_diff _ _ _ (by decide:(0:Fin 4)≠3),freeze_diff _ _ _ (by decide:(1:Fin 4)≠3),
  freeze_diff _ _ _ (by decide:(2:Fin 4)≠3),hX,Matrix.cons_val_one,Matrix.cons_val_succ,
  Matrix.cons_val_zero]
 ring

theorem comparison(P Q R S:Form k):
  speed P Q*S^3-speed R S*Q^3 =
   flow P Q (P*S-R*Q)*(Q*S^2) +
   (P*S-R*Q)*(Q^2*(S*pderiv 2 R-R*pderiv 2 S) -
    S*(S*flow P Q Q+Q*flow P Q S)):=by
 simp only[speed,flow,pderiv_mul,map_sub]
 ring

def relation{A:Type} [CommRing A](a b c d e f h i p q J:A):=
 a*J^2+(b*p^2+c*p*q+d*q^2)*q*J +
  (e*p^3+f*p^2*q+h*p*q^2+i*q^3)*q^3

theorem homogeneous{A:Type} [CommRing A](a b c d e f h i p q J s:A):
  relation a b c d e f h i (p*s) (q*s) (J*s^3) =
   relation a b c d e f h i p q J*s^6:=by
 unfold relation;ring

def secant{A:Type} [CommRing A](a b c d p q J L:A):=
 a*(J+L)+(b*p^2+c*p*q+d*q^2)*q

theorem secant_dvd{A:Type} [CommRing A]{a b c d e f h i p r q J L:A}
  (h₁:relation a b c d e f h i p q J=0)
  (h₂:relation a b c d e f h i r q L=0):
  p-r∣(J-L)*secant a b c d p q J L:=by
 refine⟨-((b*(p+r)+c*q)*q*L+(e*(p^2+p*r+r^2)+f*(p+r)*q+h*q^2)*q^3),?_⟩
 unfold secant
 unfold relation at h₁ h₂
 linear_combination h₁-h₂

theorem freeze_part(z:k)(H:MvPolynomial (Fin 4) (Polynomial k))(i j:ℕ):
  atZ z (part H i j)=part H i j:=by
 have hc (p:Polynomial k):atZ z (Polynomial.eval₂ C (X 0) p)=Polynomial.eval₂ C (X 0) p:=by
  have hh:(atZ z).comp (liftX (k:=k))=liftX:=by ext c<;>simp[liftX]
  exact DFunLike.congr_fun hh p
 rw[part,map_sum]
 refine Finset.sum_congr rfl fun d hd=> ?_
 split
 · rw[map_mul,map_mul,map_pow,map_pow,atZ_X,atZ_X]
   exact congrArg (fun x:Form k=>x*X 1^d 0*X 2^d 1) (hc _)
 exact map_zero _

def charge(H:MvPolynomial (Fin 4) (Polynomial k))(P Q R S:Form k):=
 secant (part H 0 2) (part H 2 1) (part H 1 1) (part H 0 1)
  (P*S) (Q*S) (speed P Q*S^3) (speed R S*Q^3)

theorem specialize_relation(h:FormalFlow P Q H)(hw:weightedTotalDegree Fin.val H≤7)
  (z:k)(S:Form k):
  relation (part H 0 2) (part H 2 1) (part H 1 1) (part H 0 1)
   (part H 3 0) (part H 2 0) (part H 1 0) (part H 0 0)
   (atZ z P*S) (atZ z Q*S) (speed (atZ z P) (atZ z Q)*S^3)=0:=by
 rw[homogeneous]
 have hp:=congrArg (atZ z) (h.cleared_eq_zero hw)
 simp only[cleared,map_add,map_mul,map_pow,freeze_part,freeze_speed,map_zero] at hp
 exact mul_eq_zero_of_left hp (S^6)

theorem divisible(h:FormalFlow P Q H)(h':FormalFlow R S H)
  (hw:weightedTotalDegree Fin.val H≤7)(z t:k):
  let p:=atZ z P
  let q:=atZ z Q
  let r:=atZ t R
  let s:=atZ t S
  p*s-r*q∣flow p q (p*s-r*q)*(q*s^2*charge H p q r s):=by
 dsimp only
 have h₁:=specialize_relation h hw z (atZ t S)
 have h₂:=specialize_relation h' hw t (atZ z Q)
 rw[mul_comm (atZ t S) (atZ z Q)] at h₂
 have hd:=secant_dvd h₁ h₂
 rw[comparison,add_mul] at hd
 rw[←mul_assoc _ _ (charge ..)]
 exact(dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).mp hd

end
section
variable{k R A:Type} [Field k][CommRing R][CommRing A]
 {H:MvPolynomial (Fin 4) (Polynomial k)}
local notation "Pc" => Polynomial.C
local notation "Px" => Polynomial.X
set_option maxHeartbeats 3800000
set_option maxRecDepth 15000
private def diff(ω:MvPolynomial (Fin 4) R →+* A):
  MvPolynomial (Fin 4) R →+* TrivSqZeroExt A A where
 toFun t:=(ω t,ω (pderiv 3 t))
 map_one':=by apply TrivSqZeroExt.ext<;>simp[pderiv_one]
 map_zero':=by apply TrivSqZeroExt.ext<;>simp
 map_add':=by intro a b;apply TrivSqZeroExt.ext<;>simp
 map_mul':=by
  intro a b
  apply TrivSqZeroExt.ext<;>simp[pderiv_mul,smul_eq_mul]<;>ring

private theorem fst(ω:MvPolynomial (Fin 4) R →+* A)(x:MvPolynomial (Fin 4) R):
  (diff ω x).fst=ω x:=rfl
private theorem snd(ω:MvPolynomial (Fin 4) R →+* A)(x:MvPolynomial (Fin 4) R):
  (diff ω x).snd=ω (pderiv 3 x):=rfl

theorem p3(hw:weightedTotalDegree Fin.val H≤7)(ω:Form k →+* A)(V W:A):
  image ω V W (pderiv 3 H) =
   2*ω (part H 0 2)*W +
   (ω (part H 2 1)*V^2+ω (part H 1 1)*V+ω (part H 0 1)):=by
 have hh:image (diff ω) (V,0) (W,1)=diff (image ω V W):=by
  ext c
  all_goals first
   | (simp[image,fst,snd,pderiv_C,Pi.single_apply];done)
   | (fin_cases c<;>simp[image,fst,snd,pderiv_C,Pi.single_apply])
 have ht:=expand hw (diff ω) (V,0) (W,1)
 rw[hh] at ht
 have hd:=congrArg TrivSqZeroExt.snd ht
 simp[fst,snd,part_pderiv,pow_succ,smul_eq_mul] at hd
 simpa only[sq] using hd.trans (by ring)

theorem image_sample(g:Polynomial k)(z:k)(V W:Polynomial k):
  image (sample z g) V W=eval ![g,g.derivative,V,W]:=by
 have he:Polynomial.eval₂RingHom ((sample z g).comp C) (sample z g (X 0)) =
   RingHom.id (Polynomial k):=by ext c<;>simp[point]
 rw[image,he]
 simp[point];rfl

theorem sample_freeze(g:Polynomial k)(z t:k)(F:Form k):
  sample z g (atZ t F)=sample t g F:=by
 suffices (sample z g).comp (atZ t)=sample t g from DFunLike.congr_fun this F
 ext i
 · simp
 · fin_cases i<;>simp[point]

theorem speed_sample{P Q:Form k}{z:k}{g:Polynomial k}
  (he:sample z g Q*g.derivative.derivative=sample z g P):
  sample z g (speed P Q)=sample z g Q^3*g.derivative.derivative.derivative:=by
 have hd:=congrArg Polynomial.derivative he
 rw[Polynomial.derivative_mul] at hd
 rw[speed,map_sub,map_mul,map_mul,flow_apply he,flow_apply he,←hd,←he]
 ring

theorem coeff_ne(hw:weightedTotalDegree Fin.val H≤7)(g:Polynomial k)(z:k)
  (hn:eval ![g,g.derivative,g.derivative.derivative,g.derivative.derivative.derivative]
   (pderiv 3 H)≠0):
  2*sample z g (part H 0 2)*g.derivative.derivative.derivative +
   (sample z g (part H 2 1)*g.derivative.derivative^2 +
    sample z g (part H 1 1)*g.derivative.derivative+sample z g (part H 0 1))≠0:=by
 rw[←p3 hw,image_sample]
 exact hn

end
section
variable{k:Type} [Field k][CharP k 2130706433]
local notation "Pc" => Polynomial.C
local notation "Px" => Polynomial.X
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000
theorem atZ_offset(z:k)(g:Polynomial k):atZ z (offset g)= offset g:=by
 have h:(atZ z).comp (liftX (k:=k))=liftX:=by ext c<;>simp[liftX]
 rw[offset,map_sub,←RingHom.comp_apply,h]
 simp

theorem step_up{P Q W U:Form k}{g:Polynomial k}(hn:chart g (flow P Q (offset g))≠0)
  (hu:chart g U≠0)(hW:atZ 0 W=W)(hd:W∣flow P Q W*U)
  (n:ℕ)(hc:n+1<2130706433)(hm:offset g^(n+1)∣W):
  offset g^(n+1+1)∣W:=by
 obtain⟨L,hL⟩:=hm
 have hdk:offset g^n*offset g∣flow P Q W*U:=by
  rw[←pow_succ]
  exact dvd_trans (show offset g^(n+1)∣W from ⟨L,hL⟩) hd
 have hcut:offset g∣ ↑(n+1:ℕ)*flow P Q (offset g)*L*U:=by
  apply(mul_dvd_mul_iff_left (pow_ne_zero n (offset_ne g))).mp
  rw[hL,flow_mul,flow_succ,add_mul] at hdk
  have hsub:offset g^n*offset g∣offset g^(n+1)*flow P Q L*U:=
   by rw[←pow_succ];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  convert (dvd_add_left hsub).mp hdk using 1
  ring
 have ht:=map_dvd (chart g) hcut
 rw[chart_offset,zero_dvd_iff,map_mul,map_mul,map_mul,map_natCast] at ht
 have hnc:(↑(n+1:ℕ):Polynomial (Polynomial k))≠0:=by
  intro he
  exact hc.not_ge (Nat.le_of_dvd (Nat.succ_pos _) ((CharP.cast_eq_zero_iff _ 2130706433 _).mp he))
 have hz:=(mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right hu)).resolve_left (mul_ne_zero hnc hn)
 have hx:=chart_kernel g L hz
 rw[←hW,hL,map_mul,map_pow,atZ_offset,pow_succ _ (n+1)]
 exact mul_dvd_mul_left _ hx

theorem identity{P Q W U:Form k}{g:Polynomial k}(hq:chart g Q≠0)
  (hW:atZ 0 W=W)(hd:W∣flow P Q W*U)
  (hu:chart g U≠0)(hm:chart g W=0)(hw:degreeOf 1 W≤170):W=0:=by
 have hh:chart g (flow P Q (offset g))≠0:=by
  rw[chart_direction]
  exact mul_ne_zero hq (Polynomial.X_sub_C_ne_zero _)
 have step (n:ℕ) (hc:n≤170):offset g^(n+1)∣W:=by
  induction n with
  | zero=>simpa only[Nat.zero_add,pow_one,hW] using chart_kernel g W hm
  | succ n ih=>exact step_up hh hu hW hd n (by omega) (ih (by omega))
 by_contra hne
 have hm₁:1≤degreeOf 1 (offset g):=by
  by_contra! he
  have hx:pderiv 1 (offset g)=0:=pderiv_eq_zero_of_notMem_vars fun h=>
   mem_vars_iff_degreeOf_ne_zero.mp h (show degreeOf 1 (offset g)=0 by omega)
  simp[offset,(lift_diff g).1] at hx
 obtain⟨A,hA⟩:=step 170 le_rfl
 have ha:A≠0:=by intro e;simp[e,hne] at hA
 rw[hA,degreeOf_mul_eq (pow_ne_zero _ (offset_ne g)) ha,degreeOf_pow_eq _ _ _ (offset_ne g)] at hw
 omega

end
end Aster71.Plane.QuadTaylor.FormalFlow.Line
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.FormalFlow
section
set_option backward.isDefEq.respectTransparency false
section
open MvPolynomial
variable{k:Type} [Field k]{P Q R S:Form k}
 {H:MvPolynomial (Fin 4) (Polynomial k)}
local notation "Pc" => Polynomial.C
local notation "Px" => Polynomial.X
open Line
set_option maxHeartbeats 4500000
set_option maxRecDepth 24000
theorem Line.on_path(g:Polynomial k)(F:Form k):
  (Line.chart g F).eval g.derivative=sample 0 g F:=by
 suffices (Polynomial.evalRingHom g.derivative).comp (Line.chart g)=sample 0 g from
  DFunLike.congr_fun this F
 ext i
 · simp[Line.chart]
 · fin_cases i<;>simp[Line.chart,point]

theorem Line.nonzero(g:Polynomial k){F:Form k}(h:sample 0 g F≠0):
  Line.chart g F≠0:=by
 intro he
 exact h (by rw[←Line.on_path,he,Polynomial.eval_zero])

theorem Line.regular(hw:weightedTotalDegree Fin.val H≤7)(g:Polynomial k)
  (he:sample 0 g Q*g.derivative.derivative=sample 0 g P)
  (hq:sample 0 g Q≠0)(hs:sample 0 g S≠0)
  (hn:eval ![g,g.derivative,g.derivative.derivative,g.derivative.derivative.derivative]
   (pderiv 3 H)≠0)
  (hf:sample 0 g P*sample 0 g S=sample 0 g R*sample 0 g Q):
  Line.chart g (Q*S^2*Line.charge H P Q R S)≠0:=by
 have he':sample 0 g S*g.derivative.derivative=sample 0 g R:=by
  apply mul_right_cancel₀ hq
  rw[←hf,←he];ring
 have hv:=Line.coeff_ne hw g 0 hn
 apply Line.nonzero
 rw[map_mul,map_mul,map_pow]
 refine mul_ne_zero (mul_ne_zero hq (pow_ne_zero _ hs)) ?_
 convert mul_ne_zero (pow_ne_zero 3 (mul_ne_zero hq hs)) hv using 1
 simp only[Line.charge,Line.secant,map_mul,map_add,map_pow,
  Line.speed_sample he,Line.speed_sample he',←he]
 ring

theorem line_identity[Infinite k][CharP k 2130706433]
  (h:FormalFlow P Q H)(h':FormalFlow R S H)(hw:weightedTotalDegree Fin.val H≤7)
  (hd:∀A∈({P,Q,R,S}:Set (Form k)),degreeOf 1 A≤85)
  (g:Polynomial k)(z z':k)
  (he:sample z g Q*g.derivative.derivative=sample z g P)
  (hq:sample z g Q≠0)(hs:sample z' g S≠0)
  (hn:eval ![g,g.derivative,g.derivative.derivative,g.derivative.derivative.derivative]
   (pderiv 3 H)≠0)
  (hv:∀v:Polynomial k,
   let ev:=fun c=>eval₂Hom Pc ![Px,g,v,Pc c]
   ev z P*ev z' S=ev z' R*ev z Q):
  ∀y v:Polynomial k,
   let ev:=fun c=>eval₂Hom Pc ![Px,y,v,Pc c]
   ev z P*ev z' S=ev z' R*ev z Q:=by
 have hm:Line.chart g (atZ z P*atZ z' S-atZ z' R*atZ z Q)=0:=by
  apply Polynomial.funext
  intro v
  rw[map_sub,map_mul,map_mul,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,
   chart_sample,chart_sample,chart_sample,chart_sample,Polynomial.eval_zero]
  exact sub_eq_zero.mpr (hv v)
 have hf:=congrArg (Polynomial.eval g.derivative) hm
 rw[Line.on_path,Polynomial.eval_zero,map_sub,map_mul,map_mul,sub_eq_zero] at hf
 have hq':sample 0 g (atZ z Q)≠0:=by rw[sample_freeze];exact hq
 have he':sample 0 g (atZ z Q)*g.derivative.derivative=sample 0 g (atZ z P):=by
  rw[sample_freeze,sample_freeze];exact he
 have hs':sample 0 g (atZ z' S)≠0:=by rw[sample_freeze];exact hs
 have hU:=Line.regular hw g he' hq' hs' hn hf
 have hw':degreeOf 1 (atZ z P*atZ z' S-atZ z' R*atZ z Q)≤170:=by
  refine(degreeOf_sub_le ..).trans (max_le ((degreeOf_mul_le ..).trans ?_)
   ((degreeOf_mul_le ..).trans ?_))
  · exact Nat.add_le_add ((atZ_degree ..).trans (hd P (by simp)))
     ((atZ_degree ..).trans (hd S (by simp)))
  · exact Nat.add_le_add ((atZ_degree ..).trans (hd R (by simp)))
     ((atZ_degree ..).trans (hd Q (by simp)))
 have hz:=Line.identity (Line.nonzero g hq') (by simp only[map_sub,map_mul,twice])
  (Line.divisible h h' hw z z') hU hm hw'
 intro y v
 have heq:=congrArg (Polynomial.eval v) (congrArg (Line.chart y) hz)
 rw[map_zero,map_sub,map_mul,map_mul,Polynomial.eval_zero,Polynomial.eval_sub,
  Polynomial.eval_mul,Polynomial.eval_mul,chart_sample,chart_sample,chart_sample,chart_sample] at heq
 exact sub_eq_zero.mp heq

end
section
open MvPolynomial Aster71.Plane.Quad
variable{k:Type} [Field k]{P Q:Form k}{H:MvPolynomial (Fin 4) (Polynomial k)}
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
theorem map_jet(σ:k →+* k)(P Q:Form k):
  MvPolynomial.map σ (Ray.chartJetFull P Q) =
  Ray.chartJetFull (MvPolynomial.map σ P) (MvPolynomial.map σ Q):=by
 simp only[Ray.chartJetFull,Ray.chartJet,Rank.side,map_add,map_mul,map_pow,map_sub,
  MvPolynomial.map_X,pderiv_map]

theorem stable(h:FormalFlow P Q H)(σ κ:k →+* k)(hi:∀z,κ (σ z)=z)
  (ha:Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H)):
  FormalFlow (MvPolynomial.map σ P) (MvPolynomial.map σ Q) H:=by
 obtain⟨K,hK,ι,x,y,v,s,hι,hq,hh⟩:=h
 let ev:=MvPolynomial.eval₂Hom ι ![x,y,v,s]
 let η:=ι.comp κ
 let ew:=MvPolynomial.eval₂Hom η ![x,y,v,s]
 have he:ew=ev.comp (MvPolynomial.map κ):=by
  ext i<;>simp[ew,η,ev]
 have hmid:ew.comp (MvPolynomial.map σ)=ev:=by
  ext i<;>simp[ew,η,ev,hi]
 have hmap (R:Form k):ew (MvPolynomial.map σ R)=ev R:=
  DFunLike.congr_fun hmid R
 refine⟨K,hK,η,x,y,v,s,?_,?_,?_⟩
 · change Function.Injective ew
   rw[he]
   exact hι.comp (MvPolynomial.map_injective κ κ.injective)
 · change ew (MvPolynomial.map σ Q)≠0
   rw[hmap]
   exact hq
 · change MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom η x)
    ![y,v,ew (MvPolynomial.map σ P)/ew (MvPolynomial.map σ Q),
     ew (Ray.chartJetFull (MvPolynomial.map σ P) (MvPolynomial.map σ Q)) /
     ew (MvPolynomial.map σ Q)^3] H=0
   rw[←map_jet,hmap,hmap,hmap]
   let point:= ![y,v,ev P/ev Q,ev (Ray.chartJetFull P Q)/(ev Q)^3]
   let ψ:=MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom η x) point
   have hψ:ψ.comp (MvPolynomial.map (Polynomial.mapRingHom σ)) =
     MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom ι x) point:=by
    ext i<;>simp[ψ,η,hi]
   have heq:ψ (MvPolynomial.map (Polynomial.mapRingHom σ) H)=0:=by
    rw[←RingHom.comp_apply,hψ]
    exact hh
   change ψ H=0
   have hdiv:=map_dvd ψ ha.symm.dvd
   rw[heq] at hdiv
   exact zero_dvd_iff.mp hdiv

theorem reverse_associated(σ κ:k →+* k)(hi:∀z,κ (σ z)=z)
  (ha:Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H)):
  Associated H (MvPolynomial.map (Polynomial.mapRingHom κ) H):=by
 let θ:=MvPolynomial.map (σ:=Fin 4) (Polynomial.mapRingHom κ)
 have he:θ.comp (MvPolynomial.map (Polynomial.mapRingHom σ))=RingHom.id _:=by
  ext i<;>simp[θ,hi]
 have hk:θ (MvPolynomial.map (Polynomial.mapRingHom σ) H)=H:=DFunLike.congr_fun he H
 have h₁:=map_dvd θ ha.symm.dvd
 have h₂:=map_dvd θ ha.dvd
 rw[hk] at h₁ h₂
 exact associated_of_dvd_dvd h₁ h₂


end
end
section
open MvPolynomial
variable{k:Type} [Field k]{P Q:Form k}{H:MvPolynomial (Fin 4) (Polynomial k)}
theorem conjugate(h:FormalFlow P Q H)(σ:k →+* k)
  (hσ:∀z:k,σ z^2130706433=z)
  (he:Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H)):
  FormalFlow (MvPolynomial.map σ P) (MvPolynomial.map σ Q) H:=by
 let τ:=RingEquiv.ofBijective σ
  (show Function.Bijective σ from ⟨σ.injective,fun z=>⟨z^2130706433,by rw[map_pow,hσ]⟩⟩)
 exact h.stable σ τ.symm.toRingHom (fun z=>τ.symm_apply_apply z) he

theorem sample_map(σ:k →+* k)(z:k)(g:Polynomial k)(P:Form k):
  sample (σ z) (g.map σ) (MvPolynomial.map σ P)=(sample z g P).map σ:=by
 suffices (sample (σ z) (g.map σ)).comp (MvPolynomial.map σ) =
   (Polynomial.mapRingHom σ).comp (sample z g) from DFunLike.congr_fun this P
 ext i
 · simp
 · fin_cases i<;>simp[point,Polynomial.derivative_map]

end
end Aster71.Plane.QuadTaylor.FormalFlow
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
section
namespace Vertical
open FormalFlow Polynomial

variable{k K:Type} [Field k][Field K]
local notation "Frm" => MvPolynomial (Fin 4) (Polynomial k)
variable{H:MvPolynomial (Fin 4) (Polynomial k)}{P Q:Form k}

open MvPolynomial (eval₂Hom pderiv degreeOf weightedTotalDegree)


local notation "F₀" => RatFunc k
local notation "ι" => (RatFunc.C : k →+* F₀)
local notation "ιp" => (algebraMap (Polynomial k) F₀)
local notation "Ξ" => (RatFunc.X : F₀)

theorem curve_at(y v:Polynomial k)(γ:F₀)(z:k)(A:Form k):
  (curve ι Ξ (ιp y) γ (ι z) A).eval (ιp v-γ) =
    ιp (eval₂Hom Polynomial.C ![Polynomial.X,y,v,Polynomial.C z] A):=by
 rw[curve_eval,sub_add_cancel]
 suffices eval₂Hom ι ![Ξ,ιp y,ιp v,ι z] =
   (ιp).comp (eval₂Hom Polynomial.C ![Polynomial.X,y,v,Polynomial.C z]) from
  DFunLike.congr_fun this A
 apply MvPolynomial.ringHom_ext
 · intro a;simp[RatFunc.algebraMap_C]
 intro i;fin_cases i<;>simp[RatFunc.algebraMap_C,RatFunc.algebraMap_X]

theorem at_sample(g:Polynomial k)(γ:F₀)(z:k)(A:Form k):
  (curve ι Ξ (ιp g) γ (ι z) A).eval (ιp g.derivative-γ)=ιp (sample z g A):=
 curve_at g g.derivative γ z A

theorem chart_at{g:Polynomial k}(γ:F₀){z:k}
  (he:sample z g Q*g.derivative.derivative=sample z g P):
  (curve ι Ξ (ιp g) γ (ι z) Q).eval (ιp g.derivative-γ)*ιp g.derivative.derivative =
    (curve ι Ξ (ιp g) γ (ι z) P).eval (ιp g.derivative-γ) ∧
  (curve ι Ξ (ιp g) γ (ι z) (Ray.chartJetFull P Q)).eval (ιp g.derivative-γ) =
    (curve ι Ξ (ιp g) γ (ι z) Q).eval (ιp g.derivative-γ)^3 *
    ιp g.derivative.derivative.derivative:=by
 have h:Ray.chartJetFull P Q=Line.speed P Q:=by
  unfold Ray.chartJetFull Ray.chartJet Rank.side Line.speed flow
  ring
 simp only[at_sample,h,←map_mul,he,←map_pow,Line.speed_sample he]
 trivial

theorem Chart.at_common[CharP k 2130706433][Infinite k]{g:Polynomial k}{z t:k}
  {R S:Form k}{γ α e β:F₀}
  (p:Chart ι Ξ (ιp g) γ (ι z) e α P Q H)
  (q:Chart ι Ξ (ιp g) γ (ι t) e β R S H)
  (hr:(coef H (curve ι Ξ (ιp g) γ 0)).A≠0∨(coef H (curve ι Ξ (ιp g) γ 0)).B≠0)
  (hv:Varied (coef H (curve ι Ξ (ιp g) γ 0)))
  (hd:∀A∈({P,Q,R,S}:Set (Form k)),degreeOf 1 A≤85)
  (he:sample z g Q*g.derivative.derivative=sample z g P)
  (he':sample t g S*g.derivative.derivative=sample t g R)
  (hq:sample z g Q≠0)(hs:sample t g S≠0)
  (hn:MvPolynomial.eval ![g,g.derivative,g.derivative.derivative,g.derivative.derivative.derivative]
   (pderiv 3 H)≠0):
  Label.Same P Q R S z t:=by
 letI:CharP F₀ 2130706433:=charP_of_injective_ringHom (ι).injective _
 obtain⟨hV,hW⟩:=chart_at γ he
 obtain⟨hV',hW'⟩:=chart_at γ he'
 have hnn:=(map_ne_zero_iff ιp (RatFunc.algebraMap_injective k)).mpr
   (Line.coeff_ne p.weight g z hn)
 simp only[map_add,map_mul,map_pow,map_ofNat] at hnn
 have hcross:=p.common q hr hv (ιp g.derivative-γ) (ιp g.derivative.derivative)
  (ιp g.derivative.derivative.derivative) hV hW hV' hW' (by simp only[at_sample];exact hnn)
 apply line_identity p.flow q.flow p.weight hd g z t he hq hs hn
 intro v
 apply RatFunc.algebraMap_injective k
 have ha:=congrArg (eval (ιp v-γ)) hcross
 simp only[eval_mul,curve_at] at ha
 simp only[map_mul]
 exact ha

theorem Chart.along[CharP k 2130706433][Infinite k]{g:Polynomial k}{z:k}
  {γ α e:F₀}(p:Chart ι Ξ (ιp g) γ (ι z) e α P Q H)
  (hr:(coef H (curve ι Ξ (ιp g) γ 0)).A≠0∨(coef H (curve ι Ξ (ιp g) γ 0)).B≠0)
  (hv:Varied (coef H (curve ι Ξ (ιp g) γ 0)))
  (hP:degreeOf 1 P≤85)(hQ:degreeOf 1 Q≤85)
  (he:sample z g Q*g.derivative.derivative=sample z g P)
  (hq:sample z g Q≠0)
  (hn:MvPolynomial.eval ![g,g.derivative,g.derivative.derivative,g.derivative.derivative.derivative]
   (pderiv 3 H)≠0)
  (σ:k →+* k)(hσ:∀z:k,σ z^2130706433=z)
  (ha:Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
  (hfix:g.map σ=g):
  Label.Same P Q (MvPolynomial.map σ P) (MvPolynomial.map σ Q) z (σ z):=by
 have q:=p.mapped σ (Label.contact σ) (Label.contact_C σ) (Label.contact_X σ)
  (by rw[Label.contact_polynomial,hfix]) (p.flow.conjugate σ hσ ha)
 rw[Label.contact_C] at q
 have hmap (A:Form k):sample (σ z) g (MvPolynomial.map σ A)=(sample z g A).map σ:=by
  simpa only[hfix] using sample_map σ z g A
 have h₁:=congrArg (Polynomial.map σ) he
 rw[Polynomial.map_mul,←derivative_map,←derivative_map,hfix] at h₁
 have hm:sample (σ z) g (MvPolynomial.map σ Q)*g.derivative.derivative =
   sample (σ z) g (MvPolynomial.map σ P):=by rw[hmap,hmap];exact h₁
 have hq':sample (σ z) g (MvPolynomial.map σ Q)≠0:=by
  rw[hmap]
  exact(map_ne_zero_iff (Polynomial.mapRingHom σ) (Polynomial.map_injective σ σ.injective)).mpr hq
 refine p.at_common q hr hv ?_ he hm hq hq' hn
 intro A hA
 simp only[Set.mem_insert_iff,Set.mem_singleton_iff] at hA
 rcases hA with rfl|rfl|rfl|rfl<;>first | exact hP | exact hQ | rw[mapped_width];assumption

end Vertical

end
section
namespace Vertical
open FormalFlow MvPolynomial Aster71.Plane.Quad

variable{k K:Type} [Field k][Field K]
local notation "Frm" => MvPolynomial (Fin 4) (Polynomial k)
variable{H:MvPolynomial (Fin 4) (Polynomial k)}{P Q:Form k}

open MvPolynomial (eval₂Hom pderiv degreeOf weightedTotalDegree)


structure Setup(P Q:Form k) (H:Frm):Prop where
 flow:FormalFlow P Q H
 weight:weightedTotalDegree Fin.val H≤7
 total:H.totalDegree≤18
 last:degreeOf 3 H=2
 prime:Prime H
 pdeg:degreeOf 2 P≤3
 py:degreeOf 1 P≤85
 qy:degreeOf 1 Q≤85
 pz:degreeOf 3 P≤359
 qz:degreeOf 3 Q≤359
 prep:Dense.Prepared P Q
 qne:Q≠0
 cop:∀T:Form k,0<degreeOf 2 T→T∣Q→ ¬T∣P
 split:∃R B:Form k,degreeOf 2 R=1∧degreeOf 3 R=0∧degreeOf 2 B=0∧Q=R*B

structure Ready(P Q:Form k) (H:Frm) (N:Form k):Prop where
 qdeg:degreeOf 2 Q=1
 free:degreeOf 2 N=0
 ny:degreeOf 1 N≤340
 nz:degreeOf 3 N≤359
 live:N≠0
 linear:pderiv 2 Q≠0
 cross:part H 0 2*pderiv 2 Q=part H 2 1*Q
 active:part H 2 1≠0
 edge:∀{K:Type} [Field K] (φ:Form k →+* K),φ (pderiv 2 Q)≠0→φ Q=0→φ N≠0→φ P≠0

private theorem vertical_zero{F:Form k}(h:degreeOf 2 F=0):pderiv 2 F=0:=
 pderiv_eq_zero_of_notMem_vars fun hv=>(mem_vars_iff_degreeOf_ne_zero.mp hv) h

private theorem linear_derivative{F:Form k}(hF:degreeOf 2 F=1):
  pderiv 2 F≠0∧degreeOf 2 (pderiv 2 F)=0:=by
 have hne:F≠0:=by
  rintro rfl
  simp at hF
 constructor
 · obtain⟨m,hm,htop⟩:=Finset.exists_mem_eq_sup F.support
    (support_nonempty.mpr hne) (fun m=>m 2)
   rw[←degreeOf_eq_sup,hF] at htop
   let e:Fin 4 →₀ ℕ:=m-Finsupp.single 2 1
   have hm':e+Finsupp.single 2 1=m:=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
   have he:e 2+1=m 2:=by
    simpa only[Finsupp.add_apply,Finsupp.single_eq_same] using
     congrArg (fun x:Fin 4 →₀ ℕ=>x 2) hm'
   have hc:(pderiv 2 F).coeff e≠0:=by
    rw[coeff_pderiv,hm',show e 2=0 by omega]
    simpa using mem_support_iff.mp hm
   exact fun h=>hc (by simp[h])
 · apply Nat.eq_zero_of_le_zero
   apply degreeOf_le_iff.mpr
   intro e he
   have hc:=mem_support_iff.mp he
   rw[coeff_pderiv] at hc
   have hm:e+Finsupp.single 2 1∈F.support:=
    mem_support_iff.mpr (left_ne_zero_of_mul hc)
   have hd:=monomial_le_degreeOf 2 hm
   rw[Finsupp.add_apply,Finsupp.single_eq_same,hF] at hd
   omega


theorem Setup.ready(h:Setup P Q H):∃N,Ready P Q H N:=by
 obtain⟨R,B,hr,hs,hb,he⟩:=h.split
 obtain⟨N,U,hn,hnf,hny,hnz,hd⟩:=nondiv_rest h.qne h.pdeg hr hs hb he h.cop
 have hrn:=left_ne_zero_of_mul (show R*B≠0 by rw[←he];exact h.qne)
 have hbn:=right_ne_zero_of_mul (show R*B≠0 by rw[←he];exact h.qne)
 have hr₁:degreeOf 1 R≤85:=by
  have hq:=h.qy
  rw[he,degreeOf_mul_eq hrn hbn] at hq
  omega
 have hq₂:degreeOf 2 Q=1:=by rw[he,degreeOf_mul_eq hrn hbn,hr,hb]
 have hv:=h.flow.vertical_front h.weight h.qne hr hb he h.cop
 have hq:pderiv 2 Q=pderiv 2 R*B:=by
  rw[he,pderiv_mul,vertical_zero hb,mul_zero,add_zero]
 have he₂:=part_ne h.weight h.last
 have he₁:part H 2 1≠0:=by
  intro hz
  rw[hz,zero_mul] at hv
  exact mul_ne_zero he₂ (linear_derivative hr).1 hv
 have h₁:=h.py
 refine⟨N,hq₂,hnf,by omega,hnz.trans h.pz,hn,(linear_derivative hq₂).1,?_,he₁,?_⟩
 · rw[hq,←mul_assoc,hv,mul_assoc,←he]
 intro K _ φ hl hzero hh hp
 have hB:φ B≠0:=right_ne_zero_of_mul (by rw[hq,map_mul] at hl;exact hl)
 have hR:φ R=0:=by
  rw[he,map_mul] at hzero
  exact(mul_eq_zero.mp hzero).resolve_right hB
 have hφ:=congrArg φ hd
 rw[map_sub,map_mul,map_mul,hR,hp,mul_zero,zero_mul,zero_sub,neg_eq_zero] at hφ
 exact hh hφ

theorem sub_width(F:Form k)(i:Fin 4):(pderiv 2 F).degreeOf i≤F.degreeOf i:=by
 apply degreeOf_le_iff.mpr
 intro e he
 have hc:=mem_support_iff.mp he
 rw[coeff_pderiv] at hc
 have hm:e+Finsupp.single 2 1∈F.support:=mem_support_iff.mpr (left_ne_zero_of_mul hc)
 exact(Nat.le_add_right _ _).trans (by simpa only[Finsupp.add_apply] using monomial_le_degreeOf i hm)

def wedge(P Q:Form k)(a b:k):=
 Label.fixed a P*Label.fixed b Q-Label.fixed b P*Label.fixed a Q

theorem wedge_width(P Q:Form k)(a b:k)(i:Fin 4):
  (wedge P Q a b).degreeOf i≤ if i=3 then 0 else P.degreeOf i+Q.degreeOf i:=by
 apply(degreeOf_sub_le ..).trans
 have hl (a b:k):=(degreeOf_mul_le i (Label.fixed a P) (Label.fixed b Q)).trans
  (Nat.add_le_add (Label.fixed_width a P i) (Label.fixed_width b Q i))
 by_cases h:i=3<;>simpa[h] using max_le (hl a b) (hl b a)

def Certifies(P Q:Form k)(H:Frm)(T:Form k):Prop:=
 T≠0∧T.degreeOf 1≤1000∧T.degreeOf 3≤800 ∧
  ∃(N:Form k) (a b:k),Ready P Q H N ∧
   ∀{K:Type} [Field K] (φ:Form k →+* K),φ T≠0 →
    φ (pderiv 2 Q)≠0∧φ (part H 2 1)≠0∧φ N≠0 ∧
    φ (wedge P Q a b)≠0∧(φ (raw H).A≠0∨φ (raw H).B≠0)

theorem Setup.protect[Infinite k](h:Setup P Q H):∃T,Certifies P Q H T:=by
 obtain⟨N,r⟩:=h.ready
 obtain⟨a,b,ha⟩:=Label.variation h.prep
 have hx:=residual h.weight r.active h.prime h.last
 obtain⟨U,hu,hr⟩:∃U:Form k,U≠0∧(U=(raw H).A∨U=(raw H).B):=by
  rcases hx with hx|hx
  · exact⟨_,hx,Or.inl rfl⟩
  exact⟨_,hx,Or.inr rfl⟩
 let T:=pderiv 2 Q*part H 2 1*N*wedge P Q a b*U
 refine⟨T,mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero r.linear r.active) r.live) ha) hu,
  ?_,?_,N,a,b,r,?_⟩
 · have hu₁:U.degreeOf 1≤126:=by
    have hh:=raw_width h.total 1 (Or.inl rfl)
    rcases hr with rfl|rfl
    · exact hh.1
    exact hh.2
   have hw:=wedge_width P Q a b 1
   simp only[show(1:Fin 4)≠3 by decide,if_false] at hw
   apply(degreeOf_mul_le ..).trans
   apply(Nat.add_le_add ((degreeOf_mul_le ..).trans (Nat.add_le_add
    ((degreeOf_mul_le ..).trans (Nat.add_le_add
     ((degreeOf_mul_le ..).trans (Nat.add_le_add ((sub_width Q 1).trans h.qy)
      (degree_part_y h.total 2 1))) r.ny)) (hw.trans (Nat.add_le_add h.py h.qy)))) hu₁).trans
   decide
 · have hu₃:U.degreeOf 3≤0:=by
    have hh:=raw_width h.total 3 (Or.inr rfl)
    rcases hr with rfl|rfl
    · exact hh.1
    exact hh.2
   have hw:=wedge_width P Q a b 3
   rw[if_pos rfl] at hw
   apply(degreeOf_mul_le ..).trans
   apply(Nat.add_le_add ((degreeOf_mul_le ..).trans (Nat.add_le_add
    ((degreeOf_mul_le ..).trans (Nat.add_le_add
     ((degreeOf_mul_le ..).trans (Nat.add_le_add ((sub_width Q 3).trans h.qz)
     (part_free H 2 1).le)) r.nz)) hw)) hu₃).trans
   decide
 intro K _ φ ht
 simp only[T,map_mul,mul_ne_zero_iff] at ht
 refine⟨ht.1.1.1.1,ht.1.1.1.2,ht.1.1.2,ht.1.2,?_⟩
 rcases hr with rfl|rfl
 · exact Or.inl ht.2
 exact Or.inr ht.2

end Vertical

end
end Aster71.Plane.QuadTaylor.Singular
end
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular
namespace Vertical
open FormalFlow Polynomial

variable{k K:Type} [Field k][Field K]
local notation "Frm" => MvPolynomial (Fin 4) (Polynomial k)
variable{H:MvPolynomial (Fin 4) (Polynomial k)}{P Q:Form k}

open MvPolynomial (eval₂Hom pderiv degreeOf weightedTotalDegree)


local notation "F₀" => RatFunc k
local notation "ι" => (RatFunc.C : k →+* F₀)
local notation "ιp" => (algebraMap (Polynomial k) F₀)
local notation "Ξ" => (RatFunc.X : F₀)

theorem auxiliary_curve{T:Form k}(h:Setup P Q H)(hT:Certifies P Q H T)
  [Infinite K](τ:k →+* K)(ξ y v s:K)
  (hgood:eval₂Hom τ ![ξ,y,v,s] T≠0):
  ∃γ e α:K,Chart τ ξ y γ s e α P Q H ∧
  ((coef H (curve τ ξ y γ 0)).A≠0∨(coef H (curve τ ξ y γ 0)).B≠0) ∧
  Varied (coef H (curve τ ξ y γ 0)):=by
 obtain⟨_,_,_,N,a,b,r,hready⟩:=hT
 obtain⟨hq,he,hn,w,hr⟩:=hready _ hgood
 obtain⟨γ,α,e,hα,hₑ,hQ,hec,hE⟩:=centerline τ ξ y v s r.qdeg.le h.weight r.cross hq he
 have hN:eval₂Hom τ ![ξ,y,γ,s] N≠0:=by
  have hh:eval₂Hom τ ![ξ,y,γ,s] N=eval₂Hom τ ![ξ,y,v,s] N:=by
   refine MvPolynomial.eval₂Hom_congr' rfl ?_ rfl
   intro i hi _
   have hh:=MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi
   fin_cases i<;>first | rfl | exact(hh r.free).elim
  exact hh ▸ hn
 have h₁:eval₂Hom τ ![ξ,y,γ,s] (pderiv 2 Q)=α:=by
  have hh:=curve_eval τ ξ y γ s 0 (pderiv 2 Q)
  rw[zero_add,curve_diff,hQ,derivative_C_mul,derivative_X,mul_one,eval_C] at hh
  exact hh.symm
 have h₀:eval₂Hom τ ![ξ,y,γ,s] Q=0:=by
  have hh:=curve_eval τ ξ y γ s 0 Q
  rw[zero_add,hQ,eval_mul,eval_X,mul_zero] at hh
  exact hh.symm
 have hnP:(curve τ ξ y γ s P).eval 0≠0:=by
  rw[curve_eval,zero_add]
  exact r.edge _ (h₁.symm ▸ hα) h₀ hN
 have hb (A:Form k) (hA:eval₂Hom τ ![ξ,y,v,s] A≠0):curve τ ξ y γ s A≠0:=by
  intro hA'
  have hh:=curve_eval τ ξ y γ s (v-γ) A
  rw[sub_add_cancel,hA',eval_zero] at hh
  exact hA hh.symm
 refine⟨γ,e,α,⟨h.flow,h.weight,h.pdeg,hnP,hQ,hec,hE,hₑ,hα⟩,?_,?_⟩
 · rw[coef_shift τ ξ y γ 0 s,←raw_A,←raw_B]
   exact hr.imp (hb _) (hb _)
 · rw[coef_shift τ ξ y γ 0 s]
   exact varied_chart τ ξ y γ v s a b h.flow h.weight h.pz h.qz w (hb _ he)
    (by rw[hec,hE])

theorem Setup.bound[Infinite k][CharP k 2130706433]
  (h:Setup P Q H)(σ:k →+* k)(hσ:∀z:k,σ z^2130706433=z)
  (ha:Associated H (MvPolynomial.map (Polynomial.mapRingHom σ) H))
  (Λ:Finset k)(g:k→ Polynomial k)
  (hg:Set.InjOn g ↑Λ)(hfix:∀z∈Λ,(g z).map σ=g z)
  (he:∀z∈Λ,sample z (g z) Q*(g z).derivative.derivative=sample z (g z) P)
  (hn:∀z∈Λ,MvPolynomial.eval ![g z,(g z).derivative,(g z).derivative.derivative,
     (g z).derivative.derivative.derivative] (pderiv 3 H)≠0):
  Λ.card≤1800000000000000:=by
 classical
 letI:Infinite F₀:=Infinite.of_injective ι (ι).injective
 obtain⟨T,hT⟩:=h.protect
 let D (z:k):= ∀v:k,Label.axis Ξ (ιp (g z)) (ι v) (ι z) T=0
 let A:=Λ.filter D
 let B:=Λ.filter (fun z=> ¬ D z)
 have hA:A⊆Λ:=Finset.filter_subset _ _
 letI:Fact (Nat.Prime 2130706433):=
  ⟨(CharP.char_is_prime_or_zero k 2130706433).resolve_right (by decide)⟩
 have hff (z:k) (hz:z∈Λ):(g z).map (frobenius k 2130706433)=g z:=by
  ext i
  have h₁:=congrArg (fun P:Polynomial k=>P.coeff i) (hfix z hz)
  simp only[coeff_map] at h₁
  rw[coeff_map]
  exact(congrArg (fun w:k=>w^2130706433) h₁).symm.trans (hσ _)
 have hb:=Label.bound (frobenius k 2130706433) A g (hg.mono (Finset.coe_subset.mpr hA))
  (fun z hz=>hff z (hA hz)) (fun z _=>rfl)
  hT.1 hT.2.1 hT.2.2.1 (by decide) (fun z hz=>(Finset.mem_filter.mp hz).2)
 have hs:MvPolynomial.map σ Q≠0:=by
  exact(map_ne_zero_iff _ (MvPolynomial.map_injective σ σ.injective)).mpr h.qne
 have hpz:degreeOf 3 (MvPolynomial.map σ P)≤359:=by rw[mapped_width];exact h.pz
 have hqz:degreeOf 3 (MvPolynomial.map σ Q)≤359:=by rw[mapped_width];exact h.qz
 have hd:∀z∈B,Label.Same P Q (MvPolynomial.map σ P) (MvPolynomial.map σ Q) z (σ z):=by
  intro z hz
  obtain⟨hz₀,hz₁⟩:=Finset.mem_filter.mp hz
  obtain⟨v,hv⟩:=not_forall.mp hz₁
  obtain⟨γ,e,α,p,hr,hw⟩:=auxiliary_curve h hT ι Ξ (ιp (g z)) (ι v) (ι z) hv
  have hq:sample z (g z) Q≠0:=by
   intro hq
   have hp:=he z hz₀
   rw[hq,zero_mul] at hp
   have hh:=at_sample (g z) γ z Q
   rw[p.hq,eval_mul,eval_C,eval_X,hq,map_zero] at hh
   have hx:=(mul_eq_zero.mp hh).resolve_left p.an
   have hh':=at_sample (g z) γ z P
   rw[hx,←hp,map_zero] at hh'
   exact p.unit hh'
  exact p.along hr hw h.py h.qy (he z hz₀) hq (hn z hz₀) σ hσ ha (hfix z hz₀)
 have hu:=Label.distinct P Q _ _ σ hσ h.prep hs h.pz h.qz hpz hqz B hd
 have hh:A.card+B.card=Λ.card:=Finset.card_filter_add_card_filter_not ..
 omega

end Vertical

end Aster71.Plane.QuadTaylor.Singular
end
