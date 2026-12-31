import ProximityPrize.SubmissionLower.Arc025
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
set_option linter.all false

set_option Elab.async false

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
variable{k:Type} [Field k]
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (σ:=Fin 4) (R:=Polynomial k)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
section

def co:Polynomial k →+* Labels k:=(LC).comp cc

def LX(i:Fin 4):Labels k:=LC (xx i)

def jet(D f₀ f₁ f₂:Polynomial k):Fin 4→ Labels k:=
 ![LV+co D*LX 0,co f₀+co f₁*LV+co f₂*LV^2 +
  co D.derivative*LX 0+co D*LX 1,LX 2,LX 3]

def replace(v:Fin 4→ Labels k)(y:Labels k):Labels k →+* Labels k:=
 Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom co v) y

theorem replace_LC(v:Fin 4→ Labels k)(y:Labels k)(F:Form k):
  replace v y (LC F)=MvPolynomial.eval₂Hom co v F:=by
 change Polynomial.eval₂ _ y (LC F)=_
 rw[Polynomial.eval₂_C]

theorem replace_co(v:Fin 4→ Labels k)(y:Labels k)(P:Polynomial k):
  replace v y (co P)=co P:=by
 change replace v y (LC (cc P))=_
 rw[replace_LC,MvPolynomial.eval₂Hom_C]

theorem replace_LX(v:Fin 4→ Labels k)(y:Labels k)(i:Fin 4):
  replace v y (LX i)=v i:=by
 rw[LX,replace_LC,MvPolynomial.eval₂Hom_X']

theorem replace_LV(v:Fin 4→ Labels k)(y:Labels k):
  replace v y LV=y:=by
 change Polynomial.eval₂ _ y LV=_
 rw[Polynomial.eval₂_X]

def psi(D f₀ f₁ f₂:Polynomial k):Labels k →+* Labels k:=
 replace (jet D f₀ f₁ f₂) LV

theorem psi_co(D f₀ f₁ f₂ P:Polynomial k):
  psi D f₀ f₁ f₂ (co P)=co P:=replace_co _ _ _

theorem psi_LX(D f₀ f₁ f₂:Polynomial k)(i:Fin 4):
  psi D f₀ f₁ f₂ (LX i)=jet D f₀ f₁ f₂ i:=replace_LX _ _ _

theorem psi_LV(D f₀ f₁ f₂:Polynomial k):
  psi D f₀ f₁ f₂ LV=LV:=replace_LV _ _

theorem psi_smul(D f₀ f₁ f₂:Polynomial k)(s:k)(P:Labels k):
  psi D f₀ f₁ f₂ (s•P)=s•psi D f₀ f₁ f₂ P:=by
 have eq (Q:Labels k):s•Q=co (Polynomial.C s)*Q:=by
  rw[Algebra.smul_def]
  rfl
 rw[eq,map_mul,psi_co,←eq]

def psiLin(D f₀ f₁ f₂:Polynomial k):Labels k →ₗ[k] Labels k where
 toFun:=psi D f₀ f₁ f₂
 map_add':=map_add _
 map_smul':=psi_smul _ _ _ _


def atPole(D f₀ f₁ f₂:Polynomial k)(b:ℕ):Submodule k (Labels k) where
 carrier:={ P | co D^b∣psi D f₀ f₁ f₂ P }
 zero_mem':=by
  change co D^b∣psi D f₀ f₁ f₂ 0
  rw[map_zero]
  exact dvd_zero _
 add_mem':=by
  intro P Q hP hQ
  change co D^b∣psi D f₀ f₁ f₂ (P+Q)
  rw[map_add]
  exact dvd_add hP hQ
 smul_mem':=by
  intro s P hP
  change co D^b∣psi D f₀ f₁ f₂ (s•P)
  rw[psi_smul,Algebra.smul_def]
  exact dvd_mul_of_dvd_right hP _

theorem mem_atPole_iff{D f₀ f₁ f₂:Polynomial k}{b:ℕ}{P:Labels k}:
  P∈atPole D f₀ f₁ f₂ b↔co D^b∣psi D f₀ f₁ f₂ P:=Iff.rfl

end


section

variable{D y₀ P:Polynomial k}{A:Axis k}{z:k}

def gap(A:Axis k)(z:k)(y₀:Polynomial k):=
 (Polynomial.C A.anchor-Polynomial.C z)*A.unit-y₀*A.factorAt z

def linFlow(A:Axis k):=
 (A.base+Polynomial.C A.anchor*A.grad)*A.unit.derivative -
 (A.base.derivative+Polynomial.C A.anchor*A.grad.derivative)*A.unit

def quadFlow(A:Axis k):=
 A.grad.derivative*A.base-A.base.derivative*A.grad

theorem flow_identity(A:Axis k)(z:k)(y₀:Polynomial k):
  A.determinant*y₀.derivative-(linFlow A*y₀+quadFlow A*y₀^2) =
   (A.unit.derivative+A.grad*y₀.derivative+y₀*A.grad.derivative)*gap A z y₀ -
   (A.unit+A.grad*y₀)*(gap A z y₀).derivative:=by
 simp only[gap,Axis.determinant,Axis.factorAt,linFlow,quadFlow,
  Polynomial.derivative_mul,Polynomial.derivative_C,map_sub,map_add]
 ring

theorem derivative_gap(hd:D^2∣gap A z y₀):
  D∣A.determinant*y₀.derivative-(linFlow A*y₀+quadFlow A*y₀^2):=by
 rw[flow_identity]
 apply dvd_sub
 · exact dvd_mul_of_dvd_right ((dvd_pow_self _ (by decide:2≠0)).trans hd) _
 · apply dvd_mul_of_dvd_right
   obtain⟨R,he⟩:=hd
   rw[he,sq,Polynomial.derivative_mul,Polynomial.derivative_mul]
   exact dvd_add (dvd_mul_of_dvd_left (dvd_add (dvd_mul_left ..) (dvd_mul_right ..)) _)
    (dvd_mul_of_dvd_left (dvd_mul_right ..) _)

theorem refine_gap(hr:A.residue D z P)(hd:IsCoprime D (A.factorAt z)):
  ∃y₀:Polynomial k,D^2∣gap A z y₀∧D∣P-y₀:=by
 obtain⟨u,v,hu⟩:=hd
 have he:D∣gap A z P:=hr
 obtain⟨q,hq⟩:=he
 refine⟨P+D*(v*q),⟨u*q,?_⟩,⟨-(v*q),by ring⟩⟩
 unfold gap at hq ⊢
 linear_combination hq-D*q*hu

def Fits(A:Axis k)(D f₀ f₁ f₂:Polynomial k):Prop:=
 ∀(z:k) (y₀:Polynomial k),D^2∣gap A z y₀ →
  D∣y₀.derivative-(f₀+f₁*y₀+f₂*y₀^2)

theorem exists_fits(hd:IsCoprime D A.determinant):
  ∃f₁ f₂:Polynomial k,Fits A D 0 f₁ f₂:=by
 obtain⟨u,v,hu⟩:=hd
 refine⟨v*linFlow A,v*quadFlow A,?_⟩
 intro z y₀ hY
 obtain⟨q,hq⟩:=derivative_gap hY
 refine⟨u*y₀.derivative+v*q,?_⟩
 linear_combination v*hq-y₀.derivative*hu

end


section

open Sprig
open MvPolynomial

def Model(D f₀ f₁ f₂ y₀:Polynomial k)(v:Fin 4→Form k):Prop:=
 ∃U V:Form k,v 0=cc y₀+cc D*U ∧
  v 1=cc f₀+cc f₁*cc y₀+cc f₂*(cc y₀)^2 +
   cc D.derivative*U+cc D*V

theorem model_corrected{D f₀ f₁ f₂ y₀ P z₀:Polynomial k}
  (hP:D∣P-y₀)(hZ:D∣z₀)
  (hY:D∣y₀.derivative-(f₀+f₁*y₀+f₂*y₀^2))
  (A W:Polynomial k)(Q:Form k):
  Model D f₀ f₁ f₂ y₀ (corrected P z₀ A W Q):=by
 obtain⟨p,hp⟩:=hP
 obtain⟨r,hr⟩:=hY
 obtain⟨z,rfl⟩:=hZ
 have ep:P=y₀+D*p:=(sub_eq_iff_eq_add.mp hp).trans (add_comm _ _)
 have er:y₀.derivative=f₀+f₁*y₀+f₂*y₀^2+D*r:=
  (sub_eq_iff_eq_add.mp hr).trans (add_comm _ _)
 subst P
 refine⟨cc p+dial A (xx 0)*cc z,
  cc r+cc p.derivative+dial A (xx 0)*cc z.derivative +
   dial A (xx 1)*cc z, ?_, ?_⟩
 · change dial A (perturb (y₀+D*p) (D*z) 0)=_
   rw[perturb,Pi.add_apply,arc_eq]
   change dial A (cc (y₀+D*p)+xx 0*cc (D*z))=_
   simp only[map_add,map_mul,algHom_C,algebraMap_eq]
   ring
 · change dial A (perturb (y₀+D*p) (D*z) 1)=_
   rw[perturb,Pi.add_apply,arc_eq]
   change dial A (cc (y₀+D*p).derivative +
    (xx 0*cc (D*z).derivative+xx 1*cc (D*z)))=_
   simp only[map_add,Polynomial.derivative_mul,er,map_mul,map_pow,
    algHom_C,algebraMap_eq]
   ring

end


section

variable{D f₀ f₁ f₂ y₀:Polynomial k}{v:Fin 4→Form k}{P:Labels k}{b:ℕ}

theorem labels_ext{f g:Labels k →+* Labels k}
  (h₀:∀a,f (co a)=g (co a))
  (h₁:∀i,f (LX i)=g (LX i))
  (hy:f LV=g LV):f=g:=by
 refine Polynomial.ringHom_ext (fun F=> ?_) hy
 exact DFunLike.congr_fun (MvPolynomial.ringHom_ext
  (f:=f.comp LC) (g:=g.comp LC) h₀ h₁) F

def track(D y₀:Polynomial k)(v:Fin 4→Form k):Labels k →+* Labels k:=
 replace (fun i=>LC (v i)) (co D*LV+co y₀)

theorem track_co(D y₀:Polynomial k)(v:Fin 4→Form k)(R:Polynomial k):
  track D y₀ v (co R)=co R:=replace_co _ _ _

theorem track_LC(D y₀:Polynomial k)(v:Fin 4→Form k)(F:Form k):
  track D y₀ v (LC F)=LC (MvPolynomial.aeval v F):=by
 have h:(track D y₀ v).comp LC =
   (LC).comp (MvPolynomial.aeval v).toRingHom:=by
  apply MvPolynomial.ringHom_ext
  · intro a
    change track D y₀ v (co a)=LC (MvPolynomial.aeval v (cc a))
    rw[track_co,MvPolynomial.aeval_C,MvPolynomial.algebraMap_eq]
    rfl
  · intro i
    change replace _ _ (LX i)=LC (MvPolynomial.aeval v (xx i))
    rw[replace_LX,MvPolynomial.aeval_X]
 exact DFunLike.congr_fun h F

theorem track_LV(D y₀:Polynomial k)(v:Fin 4→Form k):
  track D y₀ v LV=co D*LV+co y₀:=replace_LV _ _

theorem model_track{r₀:Polynomial k}(hr:D∣D.derivative*r₀)(h:Model D f₀ f₁ f₂ y₀ v):
  ∃w:Fin 4→ Labels k,
   (replace w (co (D*r₀)*LV+co y₀)).comp (psi D f₀ f₁ f₂)=track (D*r₀) y₀ v:=by
 obtain⟨U,V,h₀,h₁⟩:=h
 obtain⟨q,hq⟩:=hr
 let w:Fin 4→ Labels k:=
  ![LC U-co r₀*LV,
   LC V+co q*LV -
    (co f₁+2*co f₂*co y₀+co f₂*co (D*r₀)*LV)*(co r₀*LV),
   LC (v 2),LC (v 3)]
 refine⟨w,labels_ext (fun a=> ?_) (fun i=> ?_) ?_⟩
 · rw[RingHom.comp_apply,psi_co,replace_co,track_co]
 · rw[RingHom.comp_apply,psi_LX]
   have he:track (D*r₀) y₀ v (LX i)=LC (v i):=replace_LX _ _ _
   rw[he]
   fin_cases i
   · change replace _ _ (LV+co D*LX 0)=LC (v 0)
     rw[h₀]
     simp only[map_add,map_mul,replace_LV,replace_LX,replace_co]
     simp only[w,Matrix.cons_val_zero]
     unfold co
     simp only[RingHom.comp_apply,map_mul]
     ring
   · change replace _ _ (co f₀+co f₁*LV+co f₂*LV^2+
      co D.derivative*LX 0+co D*LX 1)=LC (v 1)
     rw[h₁]
     simp only[map_add,map_mul,map_pow,replace_LV,replace_LX,replace_co]
     simp only[w,Matrix.cons_val_zero,Matrix.cons_val_one]
     have heq:=congrArg (co (k:=k)) hq
     simp only[map_mul] at heq
     unfold co at heq ⊢
     simp only[RingHom.comp_apply,map_mul] at heq ⊢
     linear_combination -LV*heq
   · exact replace_LX _ _ 2
   · exact replace_LX _ _ 3
 · rw[RingHom.comp_apply,psi_LV,replace_LV,track_LV]

theorem model_dvd{r₀:Polynomial k}(hr:D∣D.derivative*r₀)(h:Model D f₀ f₁ f₂ y₀ v)(hp:P∈atPole D f₀ f₁ f₂ b):
  co D^b∣track (D*r₀) y₀ v P:=by
 obtain⟨w,hw⟩:=model_track hr h
 have ht:=map_dvd (replace w (co (D*r₀)*LV+co y₀)) (mem_atPole_iff.mp hp)
 rw[map_pow,replace_co] at ht
 rw[←hw,RingHom.comp_apply]
 exact ht

theorem track_as_comp(D y₀:Polynomial k)(v:Fin 4→Form k):
  track D y₀ v =
   (Polynomial.compRingHom (co D*LV)).comp
    ((Polynomial.mapRingHom (MvPolynomial.aeval v).toRingHom).comp
     (Polynomial.taylorAlgHom (cc y₀)).toRingHom):=by
 apply Polynomial.ringHom_ext
 · intro F
   rw[track_LC]
   change _=((Polynomial.taylor (cc y₀) (LC F)).map
    (MvPolynomial.aeval v).toRingHom).comp _
   rw[Polynomial.taylor_C,Polynomial.map_C,Polynomial.C_comp]
   rfl
 · rw[track_LV]
   change _=((Polynomial.taylor (cc y₀) LV).map
    (MvPolynomial.aeval v).toRingHom).comp _
   rw[Polynomial.taylor_X,Polynomial.map_add,Polynomial.map_X,
    Polynomial.map_C,Polynomial.add_comp,Polynomial.X_comp,Polynomial.C_comp]
   change _=co D*LV+LC (MvPolynomial.aeval v (cc y₀))
   rw[MvPolynomial.aeval_C,MvPolynomial.algebraMap_eq]
   rfl

theorem track_coeff(D y₀:Polynomial k)(v:Fin 4→Form k)(P:Labels k)(j:ℕ):
  (track D y₀ v P).coeff j =
   MvPolynomial.aeval v ((Polynomial.taylor (cc y₀) P).coeff j)*(cc D)^j:=by
 rw[track_as_comp]
 change (((Polynomial.taylor (cc y₀) P).map (MvPolynomial.aeval v).toRingHom).comp
  ((LC (cc D))*LV)).coeff j=_
 rw[Polynomial.comp_C_mul_X_coeff,Polynomial.coeff_map]
 rfl

end



section

variable{Θ r₀ D f₀ f₁ f₂ y₀ g₀:Polynomial k}{v:Fin 4→Form k}
 {P Q:Labels k}{H:Form k}{l b:ℕ}{A:Axis k}{z:k}

theorem residue_coprime(hc:IsCoprime D A.determinant)(hr:A.residue D z g₀):
  IsCoprime D (A.factorAt z):=by
 obtain⟨u,v,hu⟩:=hc
 obtain⟨q,hq⟩:=hr
 refine⟨u+v*A.grad*q,v*(A.unit+A.grad*g₀), ?_⟩
 unfold Axis.factorAt at hq ⊢
 unfold Axis.determinant at hu
 linear_combination hu-v*A.grad*hq

theorem bound_swap(A:Axis k)(hp:P.natDegree≤l):
  (A.swap l P).natDegree≤l:=by
 change (polar l A.inverseNum A.inverseDen P).natDegree≤_
 rw[polar_sum hp]
 apply Polynomial.natDegree_sum_le_of_forall_le
 intro i hi
 have he:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
 rw[mul_assoc]
 exact(Polynomial.natDegree_C_mul_le ..).trans
  ((Polynomial.natDegree_mul_le).trans ((Nat.add_le_add (line_pow (line_deg ..) i)
   (line_pow (line_deg ..) (l-i))).trans (Nat.add_sub_of_le he).le))

theorem track_gap(v:Fin 4→Form k)(hY:Θ∣gap A z y₀):
  co Θ∣track Θ (Polynomial.C z) v
   (A.numerator-co y₀*A.denominator):=by
 obtain⟨q,hq⟩:=hY
 refine⟨co q-(co A.unit+co y₀*co A.grad)*LV, ?_⟩
 have hh:=congrArg (co (k:=k)) hq
 unfold gap Axis.factorAt at hh
 simp only[map_sub,map_add,map_mul,map_pow] at hh
 change track Θ (Polynomial.C z) v ((co (-A.unit)*LV+co (Polynomial.C A.anchor*A.unit)) -
  co y₀*(co A.grad*LV+co A.base))=_
 simp only[map_sub,map_add,map_mul,track_co,track_LV,map_neg]
 linear_combination hh

theorem track_term(ht:co D^b∣track Θ y₀ v P)(j:ℕ):
  co D^b∣track Θ (Polynomial.C z) v
   (LC ((Polynomial.taylor (cc y₀) P).coeff j))*(co Θ)^j:=by
 change (LC (cc D))^b∣ _ at ht
 rw[←map_pow,Polynomial.C_dvd_iff_dvd_coeff] at ht
 have h:=ht j
 rw[track_coeff] at h
 have hh:=map_dvd LC h
 rw[map_mul,map_pow,map_pow] at hh
 rw[track_LC]
 exact hh

theorem track_polar(hY:Θ∣gap A z y₀)
  (ht:co D^b∣track Θ y₀ v P)(hp:P.natDegree≤l):
  co D^b∣track Θ (Polynomial.C z) v (polar l A.numerator A.denominator P):=by
 have hd:(Polynomial.taylor (cc y₀) P).natDegree≤l:=by
  rw[Polynomial.natDegree_taylor]
  exact hp
 obtain⟨R,hR⟩:=track_gap v hY
 rw[←translated hp (cc y₀),polar_sum hd,map_sum]
 apply Finset.dvd_sum
 intro j _
 rw[map_mul,map_mul,map_pow]
 change co D^b∣ _*(track Θ (Polynomial.C z) v
  (A.numerator-co y₀*A.denominator))^j*_
 rw[hR,mul_pow,←mul_assoc]
 exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (track_term ht j) _) _

theorem label_pole(hr:D∣D.derivative*r₀)
  (hY:D*r₀∣gap A z y₀)(hv:Model D f₀ f₁ f₂ y₀ v)
  (hp:P.natDegree≤l)(hq:Q.natDegree≤l)
  (ht:A.swap l P-LC H*Q∈atPole D f₀ f₁ f₂ b)(j:ℕ):
  ∃G:Form k,cc D^b∣MvPolynomial.aeval v
   (cc (A.determinant^l)*atLabel z j P-H*G)*(cc (D*r₀))^j:=by
 have hs:(A.swap l P-LC H*Q).natDegree≤l:=
  (Polynomial.natDegree_sub_le ..).trans (max_le (bound_swap A hp)
   ((Polynomial.natDegree_C_mul_le ..).trans hq))
 have hu:=track_polar hY (model_dvd hr hv ht) hs
 rw[A.back_sub hp Q H,←map_pow LC,←map_pow cc] at hu
 change (LC (cc D))^b∣ _ at hu
 rw[←map_pow,Polynomial.C_dvd_iff_dvd_coeff] at hu
 have hb:=hu j
 rw[track_coeff,←label_eq,map_sub,label_mul,label_mul] at hb
 exact⟨_,hb⟩

open Sprig

theorem charged_pole{n:ℕ}{x:Shape}{z₀ W R:Polynomial k}{G:Form k}
  (hd:r₀∣D)(hd':D∣D.derivative*r₀)(hc:IsCoprime D A.determinant)
  (hf:Fits A D f₀ f₁ f₂)(hr:A.residue D z g₀)(hZ:D∣z₀)
  (hh:Deep (n+1) (MvPolynomial.aeval (corrected g₀ z₀ R W G) H))
  (hx:x.degree≤n)
  (hp:P.natDegree≤l)(hq:Q.natDegree≤l)
  (ht:A.swap l P-LC H*Q∈atPole D f₀ f₁ f₂ b)(j:ℕ):
  D^b∣(MvPolynomial.aeval (corrected g₀ z₀ R W G)
   (atLabel z j P)).coeff x*(D*r₀)^j:=by
 obtain⟨y₀,hY,hP⟩:=refine_gap hr (residue_coprime hc hr)
 have hv:=model_corrected hP hZ (hf z y₀ hY) R W G
 rw[pow_two] at hY
 obtain⟨G',hG'⟩:=Jet.label_pole hd' ((mul_dvd_mul_left D hd).trans hY) hv hp hq ht j
 rw[←map_pow, ←map_pow,MvPolynomial.C_dvd_iff_dvd_coeff] at hG'
 have h:=hG' x
 rw[mul_comm _ (cc ((D*r₀)^j)),MvPolynomial.coeff_C_mul,mul_comm ((D*r₀)^j),
  trial_eq hh hx,map_mul,MvPolynomial.aeval_C,
  MvPolynomial.algebraMap_eq,MvPolynomial.coeff_C_mul,mul_assoc] at h
 exact hc.pow_left.pow_right.dvd_of_dvd_mul_left h

end



section

open MvPolynomial
def shaped(k:Type)[Field k](S:Finset (ℕ×ℕ))
  (A L w:ℕ×ℕ→ℕ)(l:ℕ):Submodule k (Labels k) where
 carrier:={P | ∀i e,e∈(P.coeff i).support →
  (e 2,e 3)∈S∧e 0+e 1≤A (e 2,e 3)∧e 0+2*e 1≤L (e 2,e 3) ∧
   e 1≤w (e 2,e 3)∧i≤l}
 zero_mem':=by simp
 add_mem':=by
  intro P Q hp hq i e he
  rw[Polynomial.coeff_add] at he
  rcases Finset.mem_union.mp (MvPolynomial.support_add he) with h|h
  · exact hp i e h
  · exact hq i e h
 smul_mem':=by
  intro r P hP i e he
  rw[Polynomial.coeff_smul] at he
  exact hP i e (MvPolynomial.support_smul he)

theorem mem_shaped{S:Finset (ℕ×ℕ)}{A L w:ℕ×ℕ→ℕ}{l:ℕ}{P:Labels k}:
  P∈shaped k S A L w l↔ ∀i e,e∈(P.coeff i).support →
   (e 2,e 3)∈S∧e 0+e 1≤A (e 2,e 3)∧e 0+2*e 1≤L (e 2,e 3) ∧
    e 1≤w (e 2,e 3)∧i≤l:=Iff.rfl

end


section

open MvPolynomial

theorem model_perturb{D f₀ f₁ f₂ y₀ P Z₀:Polynomial k}
  (hP:D∣P-y₀)(hZ:D∣Z₀)
  (hy:D∣y₀.derivative-(f₀+f₁*y₀+f₂*y₀^2)):
  Model D f₀ f₁ f₂ y₀ (perturb P Z₀):=by
 obtain⟨p,hp⟩:=hP
 obtain⟨r,hr⟩:=hy
 obtain⟨z,rfl⟩:=hZ
 have ep:P=y₀+D*p:=(sub_eq_iff_eq_add.mp hp).trans (add_comm _ _)
 have er:y₀.derivative=f₀+f₁*y₀+f₂*y₀^2+D*r:=
  (sub_eq_iff_eq_add.mp hr).trans (add_comm _ _)
 subst P
 refine⟨cc p+xx 0*cc z,cc r+cc p.derivative+xx 0*cc z.derivative +
   xx 1*cc z, ?_, ?_⟩
 · rw[perturb,Pi.add_apply,arc_eq]
   change cc (y₀+D*p)+xx 0*cc (D*z)=_
   simp only[map_add,map_mul]
   ring
 · rw[perturb,Pi.add_apply,arc_eq]
   change cc (y₀+D*p).derivative +
    (xx 0*cc (D*z).derivative+xx 1*cc (D*z))=_
   simp only[map_add,Polynomial.derivative_mul,er,map_mul,map_pow]
   ring

theorem perturb_dvd{D f₀ f₁ f₂ P Z₀ K:Polynomial k}{F:Form k}{S:Axis k}{z:k}
  (hc:IsCoprime D S.determinant)(hf:Fits S D f₀ f₁ f₂)
  (hr:S.residue D z P)(hZ:D∣Z₀)
  (hk:co K∣psi D f₀ f₁ f₂ (LC F)):
  cc K∣MvPolynomial.aeval (perturb P Z₀) F:=by
 obtain⟨y₀,hy,hP⟩:=refine_gap hr (residue_coprime hc hr)
 have hv:=model_perturb hP hZ (hf z y₀ hy)
 obtain⟨w,hw⟩:=model_track (r₀:=D) (dvd_mul_left ..) hv
 have h:=map_dvd (replace w (co (D*D)*LV+co y₀)) hk
 rw[replace_co,←RingHom.comp_apply,hw,track_LC] at h
 have hh:=map_dvd (Polynomial.evalRingHom 0) h
 change Polynomial.eval 0 (LC (cc K))∣Polynomial.eval 0 (LC _) at hh
 rwa[Polynomial.eval_C,Polynomial.eval_C] at hh

end
end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
section
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{M:Type} [AddCommGroup M][Module k M]
variable{ι:Type} [Fintype ι]
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
def readPart(V U:Submodule k M):V →ₗ[k] V.map U.mkQ:=
 LinearMap.codRestrict _ (U.mkQ.domRestrict V) (fun x=>⟨x,x.property,rfl⟩)

theorem readPart_zero{V U:Submodule k M}(x:V):
  readPart V U x=0↔(x:M)∈U:=by
 rw[←Subtype.val_inj]
 change U.mkQ (x:M)=0↔_
 rw[←LinearMap.mem_ker,Submodule.ker_mkQ]

theorem readPart_onto(V U:Submodule k M):Function.Surjective (readPart V U):=by
 rintro ⟨y,x,hx,rfl⟩
 exact⟨⟨x,hx⟩,rfl⟩

theorem readSystem_onto(V:Submodule k M)(U:ι→ Submodule k M)
  (h:∀i x,x∈V→ ∃y∈V,y-x∈U i∧ ∀j,j≠i→y∈U j):
  Function.Surjective (LinearMap.pi fun i=>readPart V (U i)):=by
 intro z
 have h₁ (i:ι):∃y:V,readPart V (U i) y=z i ∧
   ∀j,j≠i→ readPart V (U j) y=0:=by
  obtain⟨x,hx⟩:=readPart_onto V (U i) (z i)
  obtain⟨y,hy,hyx,hj⟩:=h i x x.property
  refine⟨⟨y,hy⟩,?_,fun j he=>(readPart_zero _).mpr (hj j he)⟩
  rw[←hx, ←sub_eq_zero, ←map_sub,readPart_zero]
  exact hyx
 choose y hy hy' using h₁
 refine⟨∑i,y i,?_⟩
 funext i
 change readPart V (U i) (∑j,y j)=z i
 rw[map_sum,sum_eq_single i]
 · exact hy i
 · exact fun j _ hj=>hy' j i (Ne.symm hj)
 · simp

def readSystemEquiv(V W:Submodule k M)(U:ι→ Submodule k M)
  (he:∀x,x∈W↔ ∀i,x∈U i)
  (h:∀i x,x∈V→ ∃y∈V,y-x∈U i∧ ∀j,j≠i→y∈U j):
  (V.map W.mkQ) ≃ₗ[k] (∀i,V.map (U i).mkQ):=by
 let f:=readPart V W
 let g:=LinearMap.pi (fun i=>readPart V (U i))
 have hk:LinearMap.ker f=LinearMap.ker g:=by
  apply SetLike.ext
  intro x
  rw[LinearMap.mem_ker,LinearMap.mem_ker]
  change readPart V W x=0↔(fun i=>readPart V (U i) x)=0
  rw[readPart_zero,he]
  exact⟨fun hx=>funext fun i=>(readPart_zero _).mpr (hx i),
   fun hx i=>(readPart_zero _).mp (congrFun hx i)⟩
 exact((f.quotKerEquivOfSurjective (readPart_onto V W)).symm.trans
  (Submodule.quotEquivOfEq _ _ hk)).trans (g.quotKerEquivOfSurjective (readSystem_onto V U h))

theorem readSystem_rank(V W:Submodule k M)(U:ι→ Submodule k M)
  (he:∀x,x∈W↔ ∀i,x∈U i)
  (h:∀i x,x∈V→ ∃y∈V,y-x∈U i∧ ∀j,j≠i→y∈U j)
  (hf:∀i,Module.Finite k (V.map (U i).mkQ)):
  Module.Finite k (V.map W.mkQ) ∧
   finrank k (V.map W.mkQ)= ∑i,finrank k (V.map (U i).mkQ):=by
 let E:=readSystemEquiv V W U he h
 exact⟨Module.Finite.equiv E.symm,E.finrank_eq.trans (Module.finrank_pi_fintype ..)⟩

end
section
open Finset Module Contact Banner
open scoped Classical
section
variable{k:Type} [Field k]{ι:Type} [Fintype ι]
variable{D f₀ f₁ f₂ p:Polynomial k}{m b:ℕ}{P:Labels k}
set_option maxHeartbeats 325000
set_option maxRecDepth 16000
def atFactor(D f₀ f₁ f₂ p:Polynomial k)(b:ℕ):Submodule k (Labels k) where
 carrier:={ P | co p^b∣psi D f₀ f₁ f₂ P }
 zero_mem':=by
  change co p^b∣psi D f₀ f₁ f₂ 0
  rw[map_zero]
  exact dvd_zero _
 add_mem':=by
  intro P Q hP hQ
  change co p^b∣psi D f₀ f₁ f₂ (P+Q)
  rw[map_add]
  exact dvd_add hP hQ
 smul_mem':=by
  intro s P hP
  change co p^b∣psi D f₀ f₁ f₂ (s•P)
  rw[psi_smul,Algebra.smul_def]
  exact dvd_mul_of_dvd_right hP _

theorem mem_atFactor_iff:
  P∈atFactor D f₀ f₁ f₂ p b↔co p^b∣psi D f₀ f₁ f₂ P:=Iff.rfl

def Stable(V:Submodule k (Labels k)):Prop:=
 ∀a:Polynomial k, ∀P∈V,co a*P∈V

def splitPole(D f₀ f₁ f₂:Polynomial k)(p:ι→ Polynomial k)(m:ι→ℕ):=
 ⨅ i,atFactor D f₀ f₁ f₂ (p i) (m i)

theorem mem_splitPole_iff{p:ι→ Polynomial k}{m:ι→ℕ}:
  P∈splitPole D f₀ f₁ f₂ p m↔ ∀i,P∈atFactor D f₀ f₁ f₂ (p i) (m i):=
 Submodule.mem_iInf _

theorem separate_factors(p:ι→ Polynomial k)(m:ι→ℕ)
  (hp:Pairwise fun i j=>IsCoprime (p i) (p j))(i:ι):
  ∃r:Polynomial k,p i^m i∣r-1∧ ∀j,j≠i→p j^m j∣r:=by
 let q (j:ι):=p j^m j
 have hc:IsCoprime (q i) (∏j∈univ.erase i,q j):=by
  apply IsCoprime.prod_right
  intro j hj
  exact(hp (Ne.symm (mem_erase.mp hj).1)).pow
 obtain⟨a,b,h⟩:=hc
 refine⟨b * ∏j∈univ.erase i,q j,⟨-a,?_⟩,?_⟩
 · change _=q i * -a
   linear_combination h
 · exact fun j hj=>dvd_mul_of_dvd_right
    (dvd_prod_of_mem q (mem_erase.mpr ⟨hj,mem_univ j⟩)) _

abbrev residueImage{M:Type} [AddCommGroup M] [Module k M] (V U:Submodule k M):=
 V.map U.mkQ

abbrev sliceImage(V:Submodule k (Labels k)) (D f₀ f₁ f₂ p:Polynomial k) (m:ℕ):=
 @residueImage k _ (Labels k) _ _ V (atFactor D f₀ f₁ f₂ p m)

section
variable{M:Type} [AddCommGroup M][Module k M]
def residueFinite(V U:Submodule k M):Prop:=Module.Finite k (V.map U.mkQ)
def residueRank(V U:Submodule k M):ℕ:=finrank k (V.map U.mkQ)

theorem readSystem_sum(V W:Submodule k M)(U:ι→ Submodule k M)
  (he:∀x,x∈W↔ ∀i,x∈U i)
  (h:∀i x,x∈V→ ∃y∈V,y-x∈U i∧ ∀j,j≠i→y∈U j)
  (hf:∀i,residueFinite V (U i)):
  residueFinite V W∧residueRank V W= ∑i,residueRank V (U i):=
 readSystem_rank V W U he h hf
end


abbrev partFinite(V U:Submodule k (Labels k)):Prop:=
 @residueFinite k _ (Labels k) _ _ V U

abbrev partRank(V U:Submodule k (Labels k)):ℕ:=
 @residueRank k _ (Labels k) _ _ V U

theorem readFactors(V W:Submodule k (Labels k))(U:ι→ Submodule k (Labels k))
  (he:∀x,x∈W↔ ∀i,x∈U i)
  (h:∀i x,x∈V→ ∃y∈V,y-x∈U i∧ ∀j,j≠i→y∈U j)
  (hf:∀i,partFinite V (U i)):
  partFinite V W∧partRank V W= ∑i,partRank V (U i):=
 @readSystem_sum k _ ι _ (Labels k) _ _ V W U he h hf

theorem splitPole_mask(D f₀ f₁ f₂:Polynomial k)
  (p:ι→ Polynomial k)(m:ι→ℕ)
  (hp:Pairwise fun i j=>IsCoprime (p i) (p j))
  (V:Submodule k (Labels k))(hv:Stable V):
  ∀i x,x∈V→ ∃y∈V,y-x∈atFactor D f₀ f₁ f₂ (p i) (m i) ∧
   ∀j,j≠i→y∈atFactor D f₀ f₁ f₂ (p j) (m j):=by
 intro i x hx
 obtain⟨r,hr,h⟩:=separate_factors p m hp i
 refine⟨_,hv r x hx,?_,?_⟩
 · rw[mem_atFactor_iff,map_sub,map_mul,psi_co,←sub_one_mul (co r) (psi D f₀ f₁ f₂ x),←map_pow,
    ←map_one co,←map_sub co r 1]
   exact dvd_mul_of_dvd_left (map_dvd co hr) _
 · intro j hj
   rw[mem_atFactor_iff,map_mul,psi_co,←map_pow]
   exact dvd_mul_of_dvd_left (map_dvd co (h j hj)) _

theorem splitPole_rank(D f₀ f₁ f₂:Polynomial k)
  (p:ι→ Polynomial k)(m:ι→ℕ)
  (hp:Pairwise fun i j=>IsCoprime (p i) (p j))
  (V:Submodule k (Labels k))(hv:Stable V)
  (hf:∀i,partFinite V (atFactor D f₀ f₁ f₂ (p i) (m i))):
  partFinite V (splitPole D f₀ f₁ f₂ p m) ∧
   partRank V (splitPole D f₀ f₁ f₂ p m) =
    ∑i,partRank V (atFactor D f₀ f₁ f₂ (p i) (m i)):=by
 exact readFactors V (splitPole D f₀ f₁ f₂ p m) (fun i=>atFactor D f₀ f₁ f₂ (p i) (m i))
  (fun _=>mem_splitPole_iff) (splitPole_mask D f₀ f₁ f₂ p m hp V hv) hf

theorem atPole_eq(p:ι→ Polynomial k)(ν:ι→ℕ)
  (hp:Pairwise fun i j=>IsCoprime (p i) (p j))
  (hD:∃u:Polynomial k,IsUnit u∧D=u * ∏i,p i^ν i)
  (f₀ f₁ f₂:Polynomial k)(b:ℕ):
  atPole D f₀ f₁ f₂ b=splitPole D f₀ f₁ f₂ p (fun i=>ν i*b):=by
 obtain⟨u,hu,hd⟩:=hD
 have hh:co D^b=co u^b * ∏i,co (p i)^(ν i*b):=by
  rw[hd,map_mul,mul_pow,map_prod,←prod_pow]
  congr 1
  exact prod_congr rfl fun i _=>by rw[map_pow,pow_mul]
 apply SetLike.ext
 intro P
 rw[mem_atPole_iff,mem_splitPole_iff,hh,
  IsUnit.mul_left_dvd ((hu.map co).pow b)]
 let z:=fun i=>co (p i)^(ν i*b)
 change (∏i,z i)∣psi D f₀ f₁ f₂ P↔ ∀i,z i∣psi D f₀ f₁ f₂ P
 constructor
 · intro h i
   exact(dvd_prod_of_mem z (mem_univ i)).trans h
 · intro h
   exact Fintype.prod_dvd_of_coprime (s:=z) (fun i j hij=>((hp hij).map co).pow) h

end
section
variable{k:Type} [Field k]
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (σ:=Fin 4) (R:=Polynomial k)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{D f₀ f₁ f₂ p:Polynomial k}{u ν κ b:ℕ}{H:Form k}{P:Labels k}
section
set_option maxHeartbeats 300000
set_option maxRecDepth 16000
theorem coeff_dilate{R:Type} [CommRing R](d:R)(F:Polynomial R)(n:ℕ):
  (F.comp (Polynomial.C d*Polynomial.X)).coeff n=F.coeff n*d^n:=by
 induction F using Polynomial.induction_on' with
 | add A B ha hb=>rw[Polynomial.add_comp,Polynomial.coeff_add,ha,hb,Polynomial.coeff_add,add_mul]
 | monomial m a=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.mul_comp,Polynomial.C_comp,
    Polynomial.pow_comp,Polynomial.X_comp,mul_pow,←map_pow,←mul_assoc,←map_mul,
    Polynomial.coeff_C_mul_X_pow,Polynomial.coeff_C_mul_X_pow]
  split<;>simp_all

def unjet(k:Type)[Field k]:Labels k →+* Labels k:=
 replace ![0,Polynomial.X,LX 2,LX 3] (LX 0)

def drift(f₀ f₁ f₂:Polynomial k):Form k:=
 cc f₀+cc f₁*xx 0+cc f₂*xx 0^2

def originShift(F:Form k):Form k →+* Labels k:=
 MvPolynomial.eval₂Hom co ![LX 0,LC F+LV,LX 2,LX 3]

theorem originShift_C(F:Form k)(a:Polynomial k):
  originShift F (cc a)=co a:=MvPolynomial.eval₂Hom_C _ _ _

theorem originShift_X(F:Form k)(i:Fin 4):
  originShift F (xx i)= ![LX 0,LC F+LV,LX 2,LX 3] i:=
 MvPolynomial.eval₂Hom_X' _ _ _

theorem originShift_back(F H:Form k):
  (originShift F H).eval (xx 1-F)=H:=by
 induction H using MvPolynomial.induction_on with
 | C a=>rw[originShift_C];exact Polynomial.eval_C
 | add a b ha hb=>rw[map_add,Polynomial.eval_add,ha,hb]
 | mul_X a i ha=>
  rw[map_mul,Polynomial.eval_mul,ha,originShift_X]
  fin_cases i<;>simp[LX,add_comm]

theorem unjet_psi(D f₀ f₁ f₂:Polynomial k)(H:Form k):
  unjet k (psi D f₀ f₁ f₂ (LC H)) =
   (originShift (drift f₀ f₁ f₂) H).comp (co D*LV):=by
 induction H using MvPolynomial.induction_on with
 | C a=>
  change unjet k (psi D f₀ f₁ f₂ (co a))=_
  rw[psi_co,unjet,replace_co,originShift_C]
  exact Polynomial.C_comp.symm
 | add a b ha hb=>rw[map_add,map_add,map_add,ha,hb,map_add,Polynomial.add_comp]
 | mul_X a i ha=>
  rw[map_mul,map_mul,map_mul,ha,map_mul,Polynomial.mul_comp,originShift_X]
  change _*unjet k (psi D f₀ f₁ f₂ (LX i))=_
  rw[psi_LX,unjet]
  refine congrArg (fun z:Labels k=>((originShift (drift f₀ f₁ f₂) a).comp (co D*LV))*z) ?_
  fin_cases i<;>simp[jet,replace_LV,replace_LX,replace_co,Polynomial.add_comp] <;>
   simp[drift,LX,co]

end
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
section

theorem originShift_degree(F H:Form k):
  (originShift F H).natDegree≤MvPolynomial.degreeOf 1 H:=by
 conv=>lhs;rw[H.as_sum,map_sum]
 apply Polynomial.natDegree_sum_le_of_forall_le
 intro x hx
 rw[originShift,MvPolynomial.eval₂Hom_monomial,Finsupp.prod]
 apply Polynomial.natDegree_mul_le.trans
 change (LC (cc _)).natDegree+_≤_
 rw[Polynomial.natDegree_C,zero_add]
 apply(Polynomial.natDegree_prod_le _ _).trans
 refine le_trans ?_ (MvPolynomial.degreeOf_le_iff.mp le_rfl x hx)
 apply le_trans (Finset.sum_le_sum_of_subset (Finset.subset_univ x.support))
 simp[Fin.sum_univ_succ,LX,Polynomial.natDegree_pow,add_comm (LC F) LV]

theorem factor_power{A:Type} [CommRing A][IsDomain A]
  {p E q:A}(hp:Prime p){ν i m:ℕ}
  (he:p^ν∣E)(he':¬ p^(ν+1)∣E)(hi:ν*i< m)
  (hh:p^m∣q*E^i):p∣q:=by
 obtain⟨R,hR⟩:=he
 have h':¬p∣R:=by
  intro h
  apply he'
  rw[hR,pow_succ]
  exact mul_dvd_mul_left _ h
 have h₀:=(pow_dvd_pow p hi).trans hh
 rw[pow_succ,hR,mul_pow, ←pow_mul,mul_left_comm] at h₀
 have h₁:=(mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)).mp h₀
 exact(hp.dvd_or_dvd h₁).resolve_right fun h=>h' (hp.dvd_of_dvd_pow h)

theorem kappa_limit(D f₀ f₁ f₂:Polynomial k)(hp:Prime p)
  (hd:p^ν∣D)(hd':¬ p^(ν+1)∣D)
  (hH:¬cc p∣H)(hu:MvPolynomial.degreeOf 1 H≤u)
  (hk:co p^κ∣psi D f₀ f₁ f₂ (LC H)):κ≤ν*u:=by
 by_contra! hgt
 have hr:=map_dvd (unjet k) hk
 rw[map_pow,unjet_psi] at hr
 have he:unjet k (co p)=co p:=replace_co _ _ _
 rw[he] at hr
 let F:=drift f₀ f₁ f₂
 have hpc:Prime (cc p):=(MvPolynomial.prime_C_iff (Fin 4)).mpr hp
 have hh:LC (cc p)∣originShift F H:=by
  apply(Polynomial.C_dvd_iff_dvd_coeff _ _).mpr
  intro n
  by_cases hn:n≤u
  · change (LC (cc p))^κ∣(originShift F H).comp (LC (cc D)*LV) at hr
    rw[←map_pow,Polynomial.C_dvd_iff_dvd_coeff] at hr
    have hw:=hr n
    rw[coeff_dilate] at hw
    apply factor_power hpc _ _ ((Nat.mul_le_mul_left ν hn).trans_lt hgt) hw
    · rw[←map_pow]
      exact map_dvd cc hd
    · rw[←map_pow]
      intro h
      exact hd' (by simpa using (MvPolynomial.C_dvd_iff_dvd_coeff _ _).mp h 0)
  · rw[Polynomial.coeff_eq_zero_of_natDegree_lt ((originShift_degree F H).trans_lt
     (lt_of_le_of_lt hu (not_le.mp hn)))]
    exact dvd_zero _
 have ha:=map_dvd (Polynomial.evalRingHom (xx 1-F)) hh
 rw[Polynomial.coe_evalRingHom,Polynomial.eval_C,originShift_back] at ha
 exact hH ha

end
section

theorem exact_power_mul{A:Type} [CommRing A][IsDomain A]
  {p q r:A}(hp:Prime p){m κ:ℕ}
  (he:p^κ∣q)(he':¬ p^(κ+1)∣q):
  p^m∣q*r↔p^(m-κ)∣r:=by
 obtain⟨T,hT⟩:=he
 have ht:¬p∣T:=by
  intro h
  apply he'
  rw[hT,pow_succ]
  exact mul_dvd_mul_left _ h
 by_cases hm:m≤κ
 · have hh:p^m∣q*r:=
    dvd_mul_of_dvd_left ((pow_dvd_pow p hm).trans ⟨T,hT⟩) _
   simp[hh,Nat.sub_eq_zero_of_le hm]
 rw[hT,mul_assoc,←Nat.add_sub_of_le (show κ≤ m by omega),pow_add,Nat.add_sub_cancel_left,
   mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)]
 have hk:∀j:ℕ, ∀z:A,p^j∣T*z→p^j∣z:=by
  intro j
  induction j with
  | zero=>simp
  | succ j ih=>
   intro z hd
   have h₁:p∣T*z:=(dvd_pow_self p (Nat.succ_ne_zero j)).trans hd
   obtain⟨a,rfl⟩:=(hp.dvd_or_dvd h₁).resolve_left ht
   rw[pow_succ',mul_left_comm T,mul_dvd_mul_iff_left hp.ne_zero] at hd
   rw[pow_succ',mul_dvd_mul_iff_left hp.ne_zero]
   exact ih a hd
 exact⟨hk _ _,fun h=>dvd_mul_of_dvd_right h _⟩

theorem kappa_exists(D f₀ f₁ f₂:Polynomial k)(hp:Prime p)
  (hd:p^ν∣D)(hd':¬ p^(ν+1)∣D)
  (hH:¬cc p∣H)(hu:MvPolynomial.degreeOf 1 H≤u):
  ∃j≤ν*u,co p^j∣psi D f₀ f₁ f₂ (LC H) ∧
   ¬ co p^(j+1)∣psi D f₀ f₁ f₂ (LC H):=by
 let s:=(range (ν*u+1)).filter (fun i=>co p^i∣psi D f₀ f₁ f₂ (LC H))
 have hn:s.Nonempty:=⟨0,by simp[s]⟩
 obtain⟨h₁,h₂⟩:=mem_filter.mp (max'_mem s hn)
 refine⟨s.max' hn,Nat.le_of_lt_succ (mem_range.mp h₁),h₂,?_⟩
 intro h
 have hh:=kappa_limit D f₀ f₁ f₂ hp hd hd' hH hu h
 exact(Nat.not_succ_le_self _) (le_max' s _
  (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hh),h⟩))

end
end
end
section
set_option maxHeartbeats 300000
set_option maxRecDepth 16000
section
variable{k:Type} [Field k]{M:Type} [AddCommGroup M][Module k M]

theorem curtail_shift(V U W S B:Submodule k M)(g f:M →ₗ[k] M)
  (hv:Module.Finite k (V.map U.mkQ))(hs:Module.Finite k S)
  (hS:∀x∈S,f x∈V)(hw:∀x∈W,g x∈V)
  (hg:∀x,g x∈U↔x∈B):
  finrank k S+finrank k (W.map B.mkQ) ≤
   finrank k (V.map U.mkQ)+finrank k (curtail U W S g f):=by
 have h:=curtail_bound V U (W.map g) S LinearMap.id f hv hs hS
  (by rintro y ⟨x,hx,rfl⟩;exact hw x hx) (fun _=>Iff.rfl)
 have he:curtail U (W.map g) S LinearMap.id f=curtail U W S g f:=by
  apply SetLike.ext
  intro x
  rw[in_curtail,in_curtail]
  constructor
  · rintro ⟨hx,_,⟨y,hy,rfl⟩,h₁⟩
    exact⟨hx,y,hy,h₁⟩
  · rintro ⟨hx,y,hy,h₁⟩
    exact⟨hx,_,⟨y,hy,rfl⟩,h₁⟩
 rw[he,←Submodule.map_comp,shift_rank W U B g hg] at h
 exact h

end
section
variable{k:Type} [Field k]
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (σ:=Fin 4) (R:=Polynomial k)
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable{D f₀ f₁ f₂ p:Polynomial k}{u ν κ b:ℕ}{H:Form k}{P:Labels k}
section

variable{ι:Type} [Fintype ι]

theorem splitPole_mul(p:ι→ Polynomial k)(m z:ι→ℕ)
  (hp:∀i,Prime (p i))
  (hz:∀i,co (p i)^z i∣psi D f₀ f₁ f₂ (LC H))
  (hn:∀i, ¬ co (p i)^(z i+1)∣psi D f₀ f₁ f₂ (LC H))
  (P:Labels k):
  LC H*P∈splitPole D f₀ f₁ f₂ p m↔
   P∈splitPole D f₀ f₁ f₂ p (fun i=>m i-z i):=by
 rw[mem_splitPole_iff,mem_splitPole_iff]
 apply forall_congr'
 intro i
 rw[mem_atFactor_iff,mem_atFactor_iff,map_mul]
 have hx:Prime (co (p i)):=Polynomial.prime_C_iff.mpr
  ((MvPolynomial.prime_C_iff (Fin 4)).mpr (hp i))
 exact @exact_power_mul (Labels k) _ _ (co (p i)) _ _ hx (m i) (z i) (hz i) (hn i)

section
variable{M:Type} [AddCommGroup M][Module k M]
def spaceRank(S:Submodule k M):=finrank k S
def spaceFinite(S:Submodule k M):Prop:=Module.Finite k S
theorem residue_curtail(V U W S B:Submodule k M)
  (g f:M →ₗ[k] M)(hv:residueFinite V U)(hs:spaceFinite S)
  (hS:∀x∈S,f x∈V)(hw:∀x∈W,g x∈V)
  (hg:∀x,g x∈U↔x∈B):
  spaceRank S+residueRank W B≤residueRank V U+spaceRank (curtail U W S g f):=
 curtail_shift V U W S B g f hv hs hS hw hg
end

set_option maxHeartbeats 1400000 in
theorem part_curtail(V U W S B:Submodule k (Labels k))
  (g f:Labels k →ₗ[k] Labels k)
  (hv:partFinite V U)(hs: @spaceFinite k _ (Labels k) _ _ S)
  (hS:∀x∈S,f x∈V)(hw:∀x∈W,g x∈V)
  (hg:∀x,g x∈U↔x∈B):
  @spaceRank k _ (Labels k) _ _ S+partRank W B≤partRank V U +
   @spaceRank k _ (Labels k) _ _ (@curtail k _ (Labels k) _ _ U W S g f):=
 by
  have h₀:= @residue_curtail k _ (Labels k) _ _ V U W S B
  have h₁:=h₀ g f
  have h₂:=h₁ hv hs
  have h₃:=h₂ hS
  have h₄:=h₃ hw
  exact h₄ hg

theorem jet_curtail(p:ι→ Polynomial k)(v z:ι→ℕ)(b:ℕ)
  (hp:Pairwise fun i j=>IsCoprime (p i) (p j))
  (hD:∃u:Polynomial k,IsUnit u∧D=u * ∏i,p i^v i)
  (hr:∀i,Prime (p i))
  (hz:∀i,co (p i)^z i∣psi D f₀ f₁ f₂ (LC H))
  (hn:∀i, ¬ co (p i)^(z i+1)∣psi D f₀ f₁ f₂ (LC H))
  (V W S:Submodule k (Labels k))(f:Labels k →ₗ[k] Labels k)
  (hv:Stable V)(hw:Stable W)(hs: @spaceFinite k _ (Labels k) _ _ S)
  (hV:∀i,partFinite V (atFactor D f₀ f₁ f₂ (p i) (v i*b)))
  (hW:∀i,partFinite W (atFactor D f₀ f₁ f₂ (p i) (v i*b-z i)))
  (hS:∀x∈S,f x∈V)(hH:∀x∈W,LC H*x∈V):
  @spaceRank k _ (Labels k) _ _ S+(∑i,partRank W (atFactor D f₀ f₁ f₂ (p i) (v i*b-z i))) ≤
   (∑i,partRank V (atFactor D f₀ f₁ f₂ (p i) (v i*b))) +
   @spaceRank k _ (Labels k) _ _ (@curtail k _ (Labels k) _ _ (atPole D f₀ f₁ f₂ b) W S (LinearMap.mulLeft k (LC H)) f):=by
 have h₁:=splitPole_rank D f₀ f₁ f₂ p (fun i=>v i*b) hp V hv hV
 have h₂:=splitPole_rank D f₀ f₁ f₂ p (fun i=>v i*b-z i) hp W hw hW
 rw[atPole_eq p v hp hD f₀ f₁ f₂ b,←h₁.2,←h₂.2]
 exact part_curtail V (splitPole D f₀ f₁ f₂ p (fun i=>v i*b))
  W S (splitPole D f₀ f₁ f₂ p (fun i=>v i*b-z i)) (LinearMap.mulLeft k (LC H)) f
  h₁.1 hs hS hH (splitPole_mul p (fun i=>v i*b) z hr hz hn)

end
section

def factorSet(D:Polynomial k):=D.roots.toFinset

def factorLin(D:Polynomial k)(i:factorSet D):Polynomial k:=
 Polynomial.X-Polynomial.C i.val

def factorOrd(D:Polynomial k)(i:factorSet D):ℕ:=
 D.rootMultiplicity i.val

theorem factor_pairwise(D:Polynomial k):
  Pairwise fun i j=>IsCoprime (factorLin D i) (factorLin D j):=
 Polynomial.pairwise_coprime_X_sub_C (Subtype.val_injective (p:=fun a=>a∈factorSet D))

theorem factor_prime(D:Polynomial k)(i:factorSet D):Prime (factorLin D i):=
 Polynomial.prime_X_sub_C _

theorem factorization(hd:D≠0)(hs:D.Splits):
  ∃u:Polynomial k,IsUnit u∧D=u * ∏i,factorLin D i^factorOrd D i:=by
 refine⟨Polynomial.C D.leadingCoeff,((Polynomial.leadingCoeff_ne_zero.mpr hd).isUnit.map _), ?_⟩
 conv=>lhs;rw[hs.eq_prod_roots,Finset.prod_multiset_map_count]
 simp only[factorLin,factorOrd,factorSet,Polynomial.count_roots]
 rw[←Finset.prod_coe_sort]

theorem factorOrd_sum(hd:D≠0)(hs:D.Splits):
  (∑i,factorOrd D i)=D.natDegree:=by
 obtain⟨u,hu,he⟩:=factorization hd hs
 have hg (i:factorSet D):(factorLin D i).natDegree=1:=
  Polynomial.natDegree_X_sub_C _
 have hi: ∏i,factorLin D i^factorOrd D i≠0:=by
  apply prod_ne_zero_iff.mpr
  exact fun i _=>pow_ne_zero _ (factor_prime D i).ne_zero
 conv=>rhs;rw[he,Polynomial.natDegree_mul hu.ne_zero hi,Polynomial.natDegree_eq_zero_of_isUnit hu,
  zero_add,Polynomial.natDegree_prod _ _ (prod_ne_zero_iff.mp hi)]
 simp only[Polynomial.natDegree_pow,hg,mul_one]

theorem kappa_roots(hd:D≠0)(f₀ f₁ f₂:Polynomial k)
  (hH:∀i, ¬cc (factorLin D i)∣H)(hu:MvPolynomial.degreeOf 1 H≤u):
  ∃z:factorSet D→ℕ,(∀i,z i≤factorOrd D i*u) ∧
   (∀i,co (factorLin D i)^z i∣psi D f₀ f₁ f₂ (LC H)) ∧
   (∀i, ¬co (factorLin D i)^(z i+1)∣psi D f₀ f₁ f₂ (LC H)):=by
 choose z hz hdv hn using fun i=>kappa_exists D f₀ f₁ f₂ (factor_prime D i)
  (Polynomial.pow_rootMultiplicity_dvd D i.val) (Polynomial.pow_rootMultiplicity_not_dvd hd i.val)
  (hH i) hu
 exact⟨z,hz,hdv,hn⟩

theorem factorOrd_pos(D:Polynomial k)(i:factorSet D):0<factorOrd D i:=by
 have h:i.val∈D.roots:=Multiset.mem_toFinset.mp i.property
 simpa only[factorOrd,Polynomial.count_roots] using (Multiset.count_pos.mpr h)

def polePart(D:Polynomial k)(z:factorSet D→ℕ):Polynomial k:=
 ∏i,factorLin D i^z i

theorem polePart_ne(D:Polynomial k)(z:factorSet D→ℕ):polePart D z≠0:=
 prod_ne_zero_iff.mpr fun i _=>pow_ne_zero _ (factor_prime D i).ne_zero

theorem polePart_degree(D:Polynomial k)(z:factorSet D→ℕ):
  (polePart D z).natDegree= ∑i,z i:=by
 rw[polePart,Polynomial.natDegree_prod _ _ (fun i _=>pow_ne_zero _ (factor_prime D i).ne_zero)]
 simp only[Polynomial.natDegree_pow,factorLin,Polynomial.natDegree_X_sub_C,mul_one]

theorem polePart_dvd{z:factorSet D→ℕ}(hz:∀i,z i≤factorOrd D i*u):
  polePart D z∣D^u:=by
 apply Fintype.prod_dvd_of_coprime
  (s:=fun i=>factorLin D i^z i) (fun i j hij=>(factor_pairwise D hij).pow)
 intro i
 apply(pow_dvd_pow _ (hz i)).trans
 rw[pow_mul]
 exact pow_dvd_pow_of_dvd (Polynomial.pow_rootMultiplicity_dvd D i.val) u

theorem polePart_psi{z:factorSet D→ℕ}
  (hz:∀i,co (factorLin D i)^z i∣P):co (polePart D z)∣P:=by
 simp only[polePart,map_prod,map_pow]
 exact Fintype.prod_dvd_of_coprime (s:=fun i=>co (factorLin D i)^z i)
  (fun i j hij=>((factor_pairwise D hij).map co).pow) hz

end
section

theorem factor_rank_sum(hd:D≠0)(hs:D.Splits)
  (R m z:factorSet D→ℕ)(B C P J b:ℕ)
  (hz:∀i,z i≤factorOrd D i*b)
  (h:∀i,R i+factorOrd D i*B =
   (factorOrd D i*b-z i)*C+factorOrd D i*P+m i*J):
  (∑i,R i)+D.natDegree*B+(polePart D z).natDegree*C =
   D.natDegree*b*C+D.natDegree*P+(∑i,m i)*J:=by
 have h' (i:factorSet D):R i+factorOrd D i*B+z i*C =
   factorOrd D i*b*C+factorOrd D i*P+m i*J:=by
  rw[h i,add_right_comm,add_right_comm _ (factorOrd D i*P),
    ←add_mul,Nat.sub_add_cancel (hz i)]
 have H:=Finset.sum_congr (rfl:(univ:Finset (factorSet D))=_) (fun i _=>h' i)
 simp only[Finset.sum_add_distrib, ←Finset.sum_mul,factorOrd_sum hd hs] at H
 rw[polePart_degree]
 exact H


theorem m_sum_le(hd:D≠0)(hs:D.Splits)
  (m:factorSet D→ℕ)(hm:∀i,m i≤factorOrd D i):
  (∑i,m i)≤D.natDegree:=
 (Finset.sum_le_sum (s:=univ) (fun i _=>hm i)).trans_eq (factorOrd_sum hd hs)

end
section

open MvPolynomial
def Partial(P Q:Labels k):Prop:=
 ∀n,pderiv 3 (P.coeff n)=Q.coeff n

theorem Partial.add{P Q R S:Labels k}(hp:Partial P Q)(hr:Partial R S):
  Partial (P+R) (Q+S):=by
 intro n
 rw[Polynomial.coeff_add,map_add,hp n,hr n,Polynomial.coeff_add]

theorem Partial.mul{P Q R S:Labels k}(hp:Partial P Q)(hr:Partial R S):
  Partial (P*R) (Q*R+P*S):=by
 intro n
 rw[Polynomial.coeff_add,Polynomial.coeff_mul,map_sum,Polynomial.coeff_mul,
  Polynomial.coeff_mul,←Finset.sum_add_distrib]
 exact Finset.sum_congr rfl fun j _=>by rw[pderiv_mul,hp,hr]

theorem partial_LC(H:Form k):Partial (LC H) (LC (pderiv 3 H)):=by
 intro n
 simp only[Polynomial.coeff_C]
 split<;>simp

theorem partial_co(f:Polynomial k):Partial (co f) 0:=by
 change Partial (LC (cc f)) 0
 simpa only[pderiv_C,map_zero] using partial_LC (cc f)

theorem partial_LV:Partial (LV) (0:Labels k):=by
 intro n
 simp only[Polynomial.coeff_X,Polynomial.coeff_zero]
 split<;>simp

theorem partial_jet(D f₀ f₁ f₂:Polynomial k)(i:Fin 4):
  Partial (jet D f₀ f₁ f₂ i) (psi D f₀ f₁ f₂ (LC (pderiv 3 (xx i)))):=by
 have h0:Partial (LX 0) (0:Labels k):=by
  simpa[LX] using partial_LC (xx 0)
 have h1:Partial (LX 1) (0:Labels k):=by
  simpa[LX] using partial_LC (xx 1)
 have hy:Partial (LV) (0:Labels k):=partial_LV
 fin_cases i
 · simpa[jet] using hy.add ((partial_co D).mul h0)
 · simpa[jet,sq] using ((((partial_co f₀).add ((partial_co f₁).mul hy)).add
    ((partial_co f₂).mul (hy.mul hy))).add ((partial_co D.derivative).mul h0)).add
    ((partial_co D).mul h1)
 · simpa[jet,LX] using partial_LC (xx 2)
 · simpa[jet,LX] using partial_LC (xx 3)

theorem partial_psi(D f₀ f₁ f₂:Polynomial k)(H:Form k):
  Partial (psi D f₀ f₁ f₂ (LC H)) (psi D f₀ f₁ f₂ (LC (pderiv 3 H))):=by
 induction H using MvPolynomial.induction_on with
 | C f=>
  rw[pderiv_C,map_zero,map_zero]
  change Partial (psi D f₀ f₁ f₂ (co f)) 0
  rw[psi_co]
  exact partial_co f
 | add F G h j=>rw[map_add,map_add,map_add,map_add,map_add];exact h.add j
 | mul_X F i h=>
  rw[pderiv_mul,map_mul,map_mul,map_add,map_add,map_mul,map_mul,map_mul,map_mul]
  have hi:psi D f₀ f₁ f₂ (LC (xx i))=jet D f₀ f₁ f₂ i:=replace_LX _ _ _
  rw[hi]
  exact h.mul (partial_jet D f₀ f₁ f₂ i)

theorem psi_partial{K:Polynomial k}(hk:co K∣psi D f₀ f₁ f₂ (LC H)):
  co K∣psi D f₀ f₁ f₂ (LC (pderiv 3 H)):=by
 apply(Polynomial.C_dvd_iff_dvd_coeff (cc K) _).mpr
 intro n
 rw[←partial_psi D f₀ f₁ f₂ H n]
 obtain⟨A,hA⟩:=(Polynomial.C_dvd_iff_dvd_coeff (cc K) _).mp hk n
 rw[hA,pderiv_C_mul]
 exact dvd_mul_right _ _

end
end
end
end
end
end Aster71.Jet
end
noncomputable section
namespace Aster71.Sprig
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Contact MvPolynomial Finset
open scoped Classical
variable{k:Type} [Field k]{d γ δ g e:ℕ}
variable{F G R U V W H:Form k}{B K:Polynomial k}{L:ℤ}
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
set_option maxHeartbeats 350000
set_option maxRecDepth 16000
theorem cancel_pole(hn:K≠0)(hc:IsCoprime K B)
  (he:cc B*F=U)(hf:Slope g L F)(hk:cc K∣U):
  ∃Q:Form k,cc (B*K)*Q=U∧Slope g (L-K.natDegree) Q∧F=cc K*Q:=by
 rw[←he] at hk
 obtain⟨Q,hQ⟩:=(hc.map cc).dvd_of_dvd_mul_left hk
 refine⟨Q,?_,Slope.cancel hn (hQ ▸ hf),hQ⟩
 rw[map_mul,mul_assoc,←hQ,he]

theorem normalize_K(hn:K≠0)(hc:IsCoprime K B)
  (hf:cc B*F=U)(hF:Slope g ((δ:ℤ)-γ) F)(hf₀:constantCoeff F=0)
  (hg:cc B*G=V)(hG:Slope g δ G)(hg₀:constantCoeff G≠0)
  (hr:cc B*R=W)(hR:Slope g ((γ:ℤ)+δ) R)
  (h₀:cc K∣U)(h₁:cc K∣V)(h₂:cc K∣W):
  K.natDegree≤δ∧ ∃F' G' R':Form k,
   cc (B*K)*F'=U∧Slope g (((δ-K.natDegree:ℕ):ℤ)-γ) F'∧constantCoeff F'=0 ∧
   cc (B*K)*G'=V∧Slope g (δ-K.natDegree:ℕ) G'∧constantCoeff G'≠0 ∧
   cc (B*K)*R'=W∧Slope g ((γ:ℤ)+(δ-K.natDegree:ℕ)) R'∧(R=0→R'=0):=by
 obtain⟨F',hf',hF',fe⟩:=cancel_pole hn hc hf hF h₀
 obtain⟨G',hg',hG',ge⟩:=cancel_pole hn hc hg hG h₁
 obtain⟨R',hr',hR',re⟩:=cancel_pole hn hc hr hR h₂
 have hδ:=origin_bound hG
 rw[fe,map_mul,constantCoeff_C] at hf₀
 rw[ge,map_mul,constantCoeff_C] at hg₀ hδ
 have hgn:=(mul_ne_zero_iff.mp hg₀).2
 rw[Polynomial.natDegree_mul hn hgn] at hδ
 have hle:K.natDegree≤δ:=by omega
 refine⟨hle,F',G',R',hf',?_,(mul_eq_zero.mp hf₀).resolve_left hn,hg',?_,hgn,hr',?_,?_⟩
 · rw[Nat.cast_sub hle,sub_right_comm]
   exact hF'
 · rw[Nat.cast_sub hle]
   exact hG'
 · rw[Nat.cast_sub hle,←add_sub_assoc]
   exact hR'
 · intro h
   rw[re] at h
   exact(mul_eq_zero.mp h).resolve_left (MvPolynomial.C_ne_zero.mpr hn)

end Aster71.Sprig
end
noncomputable section
namespace Aster71.Sprig.Hit
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open Contact MvPolynomial Finset
open scoped Classical
variable{k:Type} [Field k][CharP k 2130706433]
variable{ι:Type}{pin msg:ι→k}{J:Finset ι}{μ:ι→ℕ}
variable{d γ δ g e:ℕ}{P Z₀:Polynomial k}{H:Form k}
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
set_option maxHeartbeats 500000
set_option maxRecDepth 16000
theorem liftK(ctx:Hit pin msg J μ H P Z₀ d γ δ g)
  (hh:Raw.index H≤8)(he:e=1∧Raw.index H≤5∨e=2)(n:ℕ)
  {K:Polynomial k}(hn:K≠0)(hc:IsCoprime K (bundle pin J μ))
  (h₀:cc K∣aeval (perturb P Z₀) H)
  (h₁:cc K∣aeval (perturb P Z₀) (pderiv 3 H))
  (h₂:cc K∣aeval (perturb P Z₀) (pderiv 3 (pderiv 3 H))):
  K.natDegree≤δ∧ ∃A Q,Lift P Z₀ (locator pin J) H γ g (e*(δ-K.natDegree)) n A Q:=by
 obtain⟨F,hf,hF,hf₀⟩:=ctx.low
 obtain⟨G,hg,hG,hg₀⟩:=ctx.middle
 obtain⟨R,hr,hR,hr₀⟩:=ctx.high
 obtain⟨hδ,F',G',R',hf',hF',hf₀',hg',hG',hg₀',hr',hR',hr₀'⟩:=
  normalize_K hn hc hf hF hf₀ hg hG hg₀ hr hR
   (dvd_mul_of_dvd_right h₀ _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h₁ _) _)
   (dvd_mul_of_dvd_right h₂ _)
 have he':e=1∧R'=0∨e=2:=he.imp_left fun h=>⟨h.1,hr₀' (hr₀ h.2)⟩
 obtain⟨Q,hq,hQ,h⟩:=solve hF' hf₀' hG' hR' he' rfl n
 refine⟨hδ,constantCoeff G'^e,Q,pow_ne_zero _ hg₀',?_,hq,hQ,?_⟩
 · rw[Polynomial.natDegree_pow]
   exact Nat.mul_le_mul_left _ (origin_bound hG')
 apply deep_two
 rw[cleared hh hf' hg' hr']
 exact h.left _

end Aster71.Sprig.Hit
end
noncomputable section
namespace Aster71.Jet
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
variable{D f₀ f₁ f₂ p:Polynomial k}{u ν κ b:ℕ}{H:Form k}{P:Labels k}
set_option maxHeartbeats 300000
set_option maxRecDepth 16000
theorem degree_one_index(F:Form k):MvPolynomial.degreeOf 1 F≤Raw.index F:=by
 apply MvPolynomial.degreeOf_le_iff.mpr
 intro x hx
 have he:=congrArg (Finsupp.weight (@Fin.val 4)) (Finsupp.single_add_erase 1 x)
 rw[map_add,Finsupp.weight_single,smul_eq_mul,show(1:Fin 4).val=1 from rfl,mul_one] at he
 exact le_trans (Nat.le_add_right ..) <| he.le.trans <| Finset.le_sup (f:=Finsupp.weight Fin.val) hx

theorem kappa_atom{R:Form k}(hd:D≠0)(f₀ f₁ f₂:Polynomial k)
  (hH:Raw.Atom R H):
  ∃z:factorSet D→ℕ,(∀i,z i≤factorOrd D i*Raw.index H) ∧
   (∀i,co (factorLin D i)^z i∣psi D f₀ f₁ f₂ (LC H)) ∧
   (∀i, ¬co (factorLin D i)^(z i+1)∣psi D f₀ f₁ f₂ (LC H)):=
 kappa_roots hd f₀ f₁ f₂ (fun i=>Contact.misses_line hH i.val) (degree_one_index H)


theorem polePart_bound{z:factorSet D→ℕ}(hd:D≠0)(hz:∀i,z i≤factorOrd D i*u):
  (polePart D z).natDegree≤D.natDegree*u:=by
 have h:=Polynomial.natDegree_le_of_dvd (polePart_dvd hz) (pow_ne_zero u hd)
 rwa[Polynomial.natDegree_pow,mul_comm] at h
end Aster71.Jet
end
