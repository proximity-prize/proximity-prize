-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Arc001
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Coprime.Lemmas
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 1100000
set_option maxRecDepth 50000
section
set_option autoImplicit false
/- AsterRect71 -/
section
/-! Consecutive singular orders give simultaneous proportionality for all
completions of the rectangular Taylor coefficient matrix. -/
noncomputable section
namespace aaa
open Polynomial Matrix
open scoped Classical
variable{E:Type} [Field E]{V W:Polynomial E}{x d a b m k n:ℕ}
theorem alm{v w:Col a b→E}(l:akC v=akC w)
  (r:alh v=alh w):v=w:=by
 have hl:v ∘ Sum.inl=w ∘ Sum.inl:=injective_ofFn a l
 have hr:v ∘ Sum.inr=w ∘ Sum.inr:=injective_ofFn b r
 funext j
 cases j with
 | inl j=>exact congrFun hl j
 | inr j=>exact congrFun hr j
namespace Primitive
variable(p:Primitive V W d x n)
theorem alv(ha:a=x+d+k)(v:Fin k→E)
  (h:alx p.A p.B a b k *ᵥ v=0):v=0:=by
 have h':p.A*ofFn k v=0:=by
  rw[←alb (b:=b) p.A p.B v
   (show p.A.natDegree+k≤a from by have:=p.aj7;omega),h]
  exact ofFn_zero _
 exact injective_ofFn _ ((mul_eq_zero.mp h').resolve_left p.ak2 |>.trans
  (ofFn_zero _).symm)
theorem ald(hv:¬Polynomial.X∣V)(ha:a=x+d+k)(hb:b+d=x+k)
  (hm:m=2*x+k)(hp:m≤n)(hk:0<k)(v:Col a b→E):
  alV V W a b m *ᵥ v=0↔ ∃w,alx p.A p.B a b k *ᵥ w=v:=by
 have hd:=p.aj8
 have hl:p.A.natDegree+k≤a:=by have:=p.aj7;omega
 have hr:p.B.natDegree+k≤b:=by omega
 rw[alW,hm]
 have H:=p.kernel (L:=akC v) (M:=alh v) hv (by omega) hk
 constructor
 · intro h
   have h₁:(akC v).natDegree<a:=ofFn_natDegree_lt (by omega) _
   have h₂:(alh v).natDegree<b:=ofFn_natDegree_lt (by omega) _
   obtain⟨C,hc,hA,hB⟩:=H.mp ⟨by omega,by omega,h⟩
   refine⟨toFn k C,alm ?_ ?_⟩
   · rw[alb _ _ _ hl,ofFn_comp_toFn_eq_id_of_natDegree_lt hc,hA,mul_comm]
   · rw[alc _ _ _ hr,ofFn_comp_toFn_eq_id_of_natDegree_lt hc,hB,mul_comm]
 rintro ⟨w,hw⟩
 refine(H.mpr ⟨ofFn k w,ofFn_natDegree_lt hk _,?_,?_⟩).2.2
 · rw[←hw,alb _ _ _ hl,mul_comm]
 · rw[←hw,alc _ _ _ hr,mul_comm]
theorem akY(hv:¬Polynomial.X∣V)(ha:a=x+d+k)(hb:b+d=x+k)
  (hm:m=2*x+k)(hp:m≤n)(hk:0<k)(e:(Fin m ⊕ Fin k) ≃ Col a b):
  ∃c:E,c≠0∧ ∀N:Matrix (Fin k) (Col a b) E,
   alH e (alV V W a b m) N=c*(N*alx p.A p.B a b k).det:=
 alK e _ _ (p.ald hv ha hb hm hp hk) (p.alv ha)
end Primitive
end aaa
end
end
/- AsterDen71 -/
section
/-! Nonvanishing of the denominator of a primitive Padé pair at the center,
and nonempty support among grid sites. -/
noncomputable section
namespace aaa
open Polynomial Finset
open scoped Classical
variable{E F J:Type} [Field E][Field F][Fintype J][DecidableEq J]
 {x w:J→E}{D n t d k:ℕ}{ρ:E →+* F}
 {V W A B:Polynomial F}
namespace Duo
variable(g:Duo x w univ D)
theorem amb(hx:∀i,x i≠0):
  eval 0 g.P*eval 0 g.S-eval 0 g.Q*eval 0 g.R≠0:=by
 rw[←eval_mul,←eval_mul,←eval_sub,g.det,akH,eval_prod]
 exact prod_ne_zero_iff.mpr fun i _=>by
  rw[eval_sub,eval_X,eval_C,zero_sub]
  exact neg_ne_zero.mpr (hx _)
theorem akV(hx:∀i,x i≠0)
  (hp:eval 0 (g.akS ρ A B)=0)(hq:eval 0 (g.akT ρ A B)=0):
  eval 0 A=0∧eval 0 B=0:=by
 let D:=g.lift ρ
 have hh:=D.amb (fun i=>(map_ne_zero_iff ρ ρ.injective).mpr (hx i))
 change eval 0 (D.P*A+D.R*B)=0 at hp
 change eval 0 (D.Q*A+D.S*B)=0 at hq
 rw[eval_add,eval_mul,eval_mul] at hp hq
 constructor
 · apply mul_left_cancel₀ hh
   rw[mul_zero]
   linear_combination eval 0 D.S*hp-eval 0 D.R*hq
 · apply mul_left_cancel₀ hh
   rw[mul_zero]
   linear_combination eval 0 D.P*hq-eval 0 D.Q*hp
theorem akU(ρ:E →+* F)(A B:Polynomial F)
  (ha:g.a+A.natDegree≤n)(hb:g.b+B.natDegree≤n)
  (hq:g.akT ρ A B≠0):
  (g.akT ρ A B).natDegree+D≤n:=by
 have H:Fit D n (g.akS ρ A B) (g.akT ρ A B):=
  (g.lift ρ).akj.combine (g.lift ρ).akk A B ha hb
 exact H.den.resolve_left hq
theorem active(hx:Function.Injective x)
  (ha:g.a+A.natDegree≤n)(hb:g.b+B.natDegree≤n)
  (hq:g.akT ρ A B≠0)(hn:n<Fintype.card J+D):
  (g.alf ρ A B).Nonempty:=by
 by_contra hempty
 have hall (i:J) (_:i∈(univ:Finset J)):eval ((ρ ∘ x) i) (g.akT ρ A B)=0:=
  not_not.mp fun h=>hempty ⟨i,(g.akN _ _ _ _).mpr h⟩
 have hh:=Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hq
  (ρ.injective.comp hx).injOn hall
 rw[card_univ] at hh
 have:=g.akU _ _ _ ha hb hq
 omega
end Duo
theorem Primitive.akW(p:Primitive V W d t n)(g:Duo x w univ D)
  (ρ:E →+* F)(u:F)(hx:∀i,x i≠0)(hn:0<n)
  (hv:eval 0 V=eval 0 (g.P.map ρ)-u*eval 0 (g.Q.map ρ))
  (hw:eval 0 W=eval 0 (g.R.map ρ)-u*eval 0 (g.S.map ρ)):
  g.akT ρ p.A p.B≠0:=by
 have hc:eval 0 (V*p.A+W*p.B)=0:=by
  obtain⟨G,hG⟩:=p.adO
  rw[hG,eval_mul,eval_pow,eval_X,zero_pow hn.ne',zero_mul]
 rw[eval_add,eval_mul,eval_mul,hv,hw] at hc
 intro h
 have hq:eval 0 (g.akT ρ p.A p.B)=0:=by rw[h,eval_zero]
 have hp:eval 0 (g.akS ρ p.A p.B)=0:=by
  unfold Duo.akT at hq
  unfold Duo.akS
  rw[eval_add,eval_mul,eval_mul] at hq ⊢
  linear_combination hc+u*hq
 obtain⟨hA,hB⟩:=g.akV hx hp hq
 obtain⟨L,M,hLM⟩:=p.gcd
 have he:=congrArg (eval (0:F)) hLM
 rw[eval_add,eval_mul,eval_mul,hA,hB,mul_zero,mul_zero,zero_add,eval_one] at he
 exact zero_ne_one he
end aaa
end
end
/- AsterPrice71 -/
section
/-! Costs of consecutive rows, shifted columns, and distinct selected Taylor
coefficients. All formulas are integral at both endpoints. -/
noncomputable section
namespace aaa
open Finset
open scoped Classical
variable{x d m a b k e:ℕ}
def akA(m:ℕ):= ∑i:Fin m,i.val
def aj3(a b:ℕ):= ∑j:Col a b,index j
def alX(e k:ℕ):=k*e+akA k
def alZ(d x k e:ℕ):=x*x-d*d+k*e
theorem akB(m:ℕ):2*akA m+m=m*m:=by
 rw[akA,Fin.sum_univ_eq_sum_range (fun i=>i),mul_comm,sum_range_id_mul_two]
 cases m<;>simp only[Nat.succ_sub_one,Nat.zero_sub]<;>ring
theorem aj4(a b:ℕ):aj3 a b=akA a+akA b:=by
 rw[aj3,Fintype.sum_sum_type]
 rfl
theorem alU(s:Finset ℕ):
  s.card*s.card≤2*(∑i∈s,i)+s.card:=by
 induction s using Finset.induction_on_max with
 | empty=>simp
 | insert i s h ih=>
  have hn:i∉s:=fun hi=>(h _ hi).false
  have hs:s⊆range i:=fun j hj=>mem_range.mpr (h j hj)
  have hc:s.card≤ i:=by simpa using card_le_card hs
  rw[card_insert_of_notMem hn,sum_insert hn]
  nlinarith only[hc,ih]
theorem alY(f:Fin k→Fin (e+k))(hf:Function.Injective f):
  (∑i,(f i).val)≤alX e k:=by
 let g:=fun i=>e+k-1-(f i).val
 have hg:Function.Injective g:=by
  intro i j h
  apply hf
  apply Fin.ext
  unfold g at h
  have:=(f i).isLt
  have:=(f j).isLt
  omega
 have hlo:=alU (univ.image g)
 rw[card_image_of_injective _ hg,card_univ,Fintype.card_fin,sum_image hg.injOn] at hlo
 have ht:(∑i,(f i).val)+(∑i,g i)+k=k*(e+k):=by
  have ht:(∑i,((f i).val+g i+1))= ∑_:Fin k,(e+k):=by
   exact sum_congr rfl fun i _=>by unfold g;have:=(f i).isLt;omega
  simpa[sum_add_distrib] using ht
 unfold alX
 nlinarith only[hlo,ht,akB k]
theorem ak8(ha:a=x+d+k)(hb:b+d=x+k)
  (hm:m=2*x+k)(hd:d≤x)(e:ℕ):
  akA m+alX e k=aj3 a b+alZ d x k e:=by
 rw[aj4,alX,alZ]
 have hx:x*x-d*d+d*d=x*x:=Nat.sub_add_cancel (Nat.mul_le_mul hd hd)
 have ha₂:=congrArg (fun i:ℕ=>i*i) ha
 have hm₂:=congrArg (fun i:ℕ=>i*i) hm
 have hb':b*b+2*d*(x+k)=(x+k)*(x+k)+d*d:=by
  rw[←hb]
  ring
 nlinarith only[hx,ha,hb,hm,ha₂,hm₂,hb',akB a,akB b,
  akB m,akB k]
theorem alE(hd:d≤x):
  akA (x+d+(x-d))=aj3 (x+d) (x-d)+(x*x-d*d):=by
 have h:=ak8 (a:=x+d) (b:=x-d) (k:=0) (m:=x+d+(x-d))
  (by omega) (by omega) (by omega) hd 0
 simpa[alX,alZ,show akA 0=0 by simp[akA]] using h
end aaa
end
end
/- AsterWeight71 -/
section
/-! Weighted costs of Taylor determinants. A nonzero matrix term uses each
column once and therefore recovers every column shift. -/
noncomputable section
namespace aaa
open Matrix Polynomial Finset abk.Geometry
open scoped Classical
variable{E σ I:Type} [Field E][Fintype I][DecidableEq I]{w:σ→ℕ}
 {c s n d x a b r q i j:ℕ}
def ajX(w:σ→ℕ)(c s i j:ℕ)(p:MvPolynomial σ E):Prop:=
 p≠0→j≤ i∧abo w ((i-j)*c+s) p
theorem ak7{M:Matrix I I (MvPolynomial σ E)}(u v h:I→ℕ)
  (hh:∀i j,ajX w c (h i) (u i) (v j) (M i j))
  (hu:(∑i,u i)≤r + ∑i,v i)(ht:(∑i,h i)≤q):
  abo w (r*c+q) M.det:=by
 rw[det_apply']
 refine abo.sum fun π _=> ?_
 rw[←map_intCast (MvPolynomial.C (σ:=σ) (R:=E))]
 refine abo.alo ?_ _
 by_cases he: ∏i,M (π i) i=0
 · rw[he]
   exact abo.zero
 have hc (i:I):=hh (π i) i (prod_ne_zero_iff.mp he i (mem_univ i))
 apply(abo.prod (fun i _=>(hc i).2)).mono
 rw[sum_add_distrib,←sum_mul,Equiv.sum_comp π h]
 refine Nat.add_le_add (Nat.mul_le_mul_right c ?_) ht
 have hu':(∑i,(u (π i)-v i))+(∑i,v i)≤r + ∑i,v i:=by
  rw[←sum_add_distrib]
  simp_rw [fun i=>Nat.sub_add_cancel (hc i).1]
  rwa[Equiv.sum_comp π u]
 omega
structure ajS(w:σ→ℕ) (c s n:ℕ) (V W:Polynomial (MvPolynomial σ E)):Prop where
 left:∀i<n,abo w (i*c+s) (V.coeff i)
 right:∀i<n,abo w (i*c+s) (W.coeff i)
variable{V W:Polynomial (MvPolynomial σ E)}
theorem ak9(h:∀i<n,abo w (i*c+s) (V.coeff i))(hi:i<n):
  ajX w c s i j ((V*Polynomial.X^j).coeff i):=by
 rw[coeff_mul_X_pow']
 split_ifs with hj
 · exact fun _=>⟨hj,h _ (by omega)⟩
 exact fun hn=>(hn rfl).elim
theorem ajS.row(h:ajS w c s n V W)(hi:i<n)(j:Col a b):
  ajX w c s i (index j) (alu V W i j):=by
 cases j with
 | inl j=>exact ak9 h.left hi
 | inr j=>exact ak9 h.right hi
theorem ajS.square(h:ajS w c s n V W)(hd:d≤x)(hn:2*x≤n):
  abo w ((x*x-d*d)*c+2*x*s) (aaa.square V W (x+d) (x-d)).det:=by
 refine ak7 (fun i=>(finSumFinEquiv i).val) index (fun _=>s)
  (fun i j=>h.row ((finSumFinEquiv i).isLt.trans_le (by omega)) j) ?_ ?_
 · rw[Equiv.sum_comp finSumFinEquiv Fin.val]
   exact le_of_eq ((alE hd).trans (add_comm _ _))
 · rw[sum_const,card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,
    smul_eq_mul,show x+d+(x-d)=2*x by omega]
end aaa
end
end
/- AsterPanel71 -/
section
/-! Clearing a common denominator in all Taylor coefficients only rescales
the prescribed rows and columns. This holds after every specialization with
a nonzero denominator. -/
noncomputable section
namespace aaa
open Polynomial Matrix Finset
open scoped Classical
variable{R E:Type} [CommRing R][Field E]{m n a b k:ℕ}
 {φ:R →+* E}{D:R}{V W:Polynomial R}{P Q:Polynomial E}
structure ajW(φ:R →+* E) (D:R) (V W:Polynomial R)
  (P Q:Polynomial E)(m:ℕ):Prop where
 unit:φ D≠0
 left:∀i< m,φ (V.coeff i)=(φ D)^i*P.coeff i
 right:∀i< m,φ (W.coeff i)=(φ D)^i*Q.coeff i
def ak5(D:R)(V W:Polynomial R)(a b m:ℕ):
  Matrix (Fin m) (Col a b) R:=
 Matrix.of fun i j=>D^index j*alu V W i j
def amc(D:R)(V W:Polynomial R)(a b:ℕ):
  Matrix (Col a b) (Col a b) R:=
 Matrix.of fun i j=>D^index j*square V W a b i j
theorem akg:
  (amc D V W a b).det =
   (∏j:Col a b,D^index j)*(square V W a b).det:=
 Matrix.det_mul_row _ _
theorem aly(h:∀i< m,φ (V.coeff i)=(φ D)^i*P.coeff i)
  {i:ℕ}(hi:i< m)(j:ℕ):
  φ (D^j*(V*Polynomial.X^j).coeff i) =
   (φ D)^i*(P*Polynomial.X^j).coeff i:=by
 rw[coeff_mul_X_pow',coeff_mul_X_pow',map_mul,map_pow]
 by_cases hh:j≤ i
 · rw[ite_eq_left hh,ite_eq_left hh,h _ (by omega),←mul_assoc,←pow_add,Nat.add_sub_of_le hh]
 rw[ite_eq_right hh,ite_eq_right hh,map_zero,mul_zero,mul_zero]
namespace ajW
variable(h:ajW φ D V W P Q n)
include h in
theorem row{i:ℕ}(hi:i<n)(j:Col a b):
  φ (D^index j*alu V W i j)=(φ D)^i*alu P Q i j:=by
 cases j with
 | inl j=>exact aly h.left hi j
 | inr j=>exact aly h.right hi j
include h in
theorem alD(hn:a+b≤n):
  φ (∏j:Col a b,D^index j)*φ (square V W a b).det =
   (∏i:Col a b,(φ D)^(finSumFinEquiv i).val)*(square P Q a b).det:=by
 rw[←map_mul, ←akg,RingHom.map_det,←det_mul_column]
 congr 1
 ext i j
 exact h.row ((finSumFinEquiv i).isLt.trans_le hn) j
include h in
theorem alG(hn:a+b≤n):
  φ (square V W a b).det=0↔(square P Q a b).det=0:=by
 have hd₁:φ (∏j:Col a b,D^index j)≠0:=by
  rw[map_prod]
  exact prod_ne_zero_iff.mpr fun i _=>by rw[map_pow];exact pow_ne_zero _ h.unit
 have hd₂:(∏i:Col a b,(φ D)^(finSumFinEquiv i).val)≠0:=
  prod_ne_zero_iff.mpr fun i _=>pow_ne_zero _ h.unit
 have hc:=congrArg (· = 0) (h.alD hn)
 simpa only[mul_eq_zero,hd₁,hd₂,false_or] using Iff.of_eq hc
include h in
theorem alJ(hn:m≤n)(e:(Fin m ⊕ Fin k) ≃ Col a b)
  (N:Matrix (Fin k) (Col a b) R):
  φ (alH e (ak5 D V W a b m) N) =
   (∏i:Fin m,(φ D)^i.val)*alH e (alV P Q a b m) (N.map φ):=by
 let v:Fin m ⊕ Fin k→E:=Sum.elim (fun i=>(φ D)^i.val) (fun _=>1)
 have hp:(∏i:Fin m,(φ D)^i.val)= ∏i,v i:=by
  simp[Fintype.prod_sum_type,v]
 rw[hp,alH,alH,RingHom.map_det, ←det_mul_column]
 congr 1
 ext i j
 cases i with
 | inl i=>exact h.row (i.isLt.trans_le hn) (e j)
 | inr i=>
  change φ (N i (e j))=1*φ (N i (e j))
  simp
end ajW
end aaa
end
end
/- AsterLaplace71 -/
section
/-! Row expansion for rectangular completions. Terms with a repeated
selected row vanish. -/
noncomputable section
namespace aaa
open Matrix Finset
open scoped Classical
variable{R I J U V:Type} [CommRing R][Fintype I][Fintype J][Fintype V]
 [DecidableEq I][DecidableEq J]
theorem alP(e:(I ⊕ J) ≃ U)(M:Matrix I U R)(N:Matrix J U R):
  alH e M N=((fromRows M N).submatrix id e).transpose.det:=
 (det_transpose _).symm
theorem alO(e:(I ⊕ J) ≃ U)(M:Matrix I U R)
  (B:Matrix J V R)(A:Matrix V U R):
  alH e M (B*A) =
   ∑f:J→V,(∏i,B i (f i))*alH e M (A.submatrix f id):=by
 simp only[alP,det_apply',transpose_apply,submatrix_apply,id_eq,
  Fintype.prod_sum_type,fromRows_apply_inl,fromRows_apply_inr,Matrix.mul_apply]
 simp_rw [prod_univ_sum (fun _:J=>(univ:Finset V)) (fun j v=>B j v*A v _),
  Fintype.piFinset_univ,mul_sum]
 rw[sum_comm]
 refine sum_congr rfl fun f _=> ?_
 refine sum_congr rfl fun π _=> ?_
 rw[prod_mul_distrib]
 ring
omit [Fintype V] in
theorem alN(e:(I ⊕ J) ≃ U)(M:Matrix I U R)
  (A:Matrix V U R){f:J→V}(h:¬Function.Injective f):
  alH e M (A.submatrix f id)=0:=by
 unfold Function.Injective at h
 push Not at h
 obtain⟨i,j,he,hij⟩:=h
 have hne:(Sum.inr i:I ⊕ J)≠Sum.inr j:=fun hh=>hij (Sum.inr.inj hh)
 unfold alH
 apply Matrix.det_zero_of_row_eq hne
 funext l
 simp only[submatrix_apply,id_eq,fromRows_apply_inr,he]
end aaa
end
end
/- AsterSelect71 -/
section
/-! Exact denominator removal on every selection of distinct extra rows.
No factorization of complementary minors is required. -/
noncomputable section
namespace aaa
open Matrix Polynomial Finset
open scoped Classical
variable{R:Type} [CommRing R]{m n a b k t:ℕ}
theorem alk(U V:Polynomial R)(j:Col a b)(i:ℕ)(hi:i< index j):
  alu U V i j=0:=by
 cases j with
 | inl j=>
  change (U*Polynomial.X^(j:ℕ)).coeff i=0
  rw[coeff_mul_X_pow',ite_eq_right (show ¬ j.val≤ i from not_le.mpr hi)]
 | inr j=>
  change (V*Polynomial.X^(j:ℕ)).coeff i=0
  rw[coeff_mul_X_pow',ite_eq_right (show ¬ j.val≤ i from not_le.mpr hi)]
def ahE(D:R)(U V:Polynomial R)(a b:ℕ)(f:Fin k→Fin n):
  Matrix (Fin k) (Col a b) R:=
 Matrix.of fun i j=>D^((f i).val-index j)*alu U V (f i) j
theorem alq(D:R)(U V:Polynomial R)(f:Fin k→Fin n)
  (i:Fin k)(j:Col a b):
  D^index j*ahE D U V a b f i j =
   D^(f i).val*alV U V a b n (f i) j:=by
 change D^index j*(D^((f i).val-index j)*alu U V (f i) j)=_*alu U V (f i) j
 rcases le_or_gt (index j) (f i).val with h|h
 · rw[←mul_assoc,←pow_add,Nat.add_sub_of_le h]
 rw[alk _ _ _ _ h,mul_zero,mul_zero,mul_zero]
theorem als(e:(Fin m ⊕ Fin k) ≃ Col a b)
  (D:R)(P Q U V:Polynomial R)(f:Fin k→Fin n):
  D^aj3 a b*alH e (alV P Q a b m) (ahE D U V a b f) =
  D^(∑i,(f i).val)*alH e (ak5 D P Q a b m)
   ((alV U V a b n).submatrix f id):=by
 let g:Fin m ⊕ Fin k→R:=Sum.elim (fun _=>1) (fun i=>D^(f i).val)
 let h:Fin m ⊕ Fin k→R:=fun i=>D^index (e i)
 have hg:D^(∑i,(f i).val)= ∏i,g i:=by
  simp[g,Fintype.prod_sum_type,prod_pow_eq_pow_sum]
 have hh:D^aj3 a b= ∏i,h i:=by
  unfold h aj3
  rw[prod_pow_eq_pow_sum,Equiv.sum_comp e index]
 rw[hh,hg,alH,alH,←det_mul_row,←det_mul_column]
 congr 1
 ext i j
 cases i with
 | inl i=>
  change D^index (e j)*alu P Q i (e j)=1*(D^index (e j)*alu P Q i (e j))
  rw[one_mul]
 | inr i=>exact alq D U V f i (e j)
def akc(e:(Fin m ⊕ Fin k) ≃ Col a b)
  (D:R)(P Q U V:Polynomial R)(B:Matrix (Fin k) (Fin (t+k)) R):R:=
 ∑f:Fin k→Fin (t+k),if Function.Injective f then
  (∏i,B i (f i))*(D^(alX t k - ∑i,(f i).val) *
   alH e (alV P Q a b m) (ahE D U V a b f)) else 0
theorem akd(e:(Fin m ⊕ Fin k) ≃ Col a b)
  (D:R)(P Q U V:Polynomial R)(B:Matrix (Fin k) (Fin (t+k)) R):
  D^aj3 a b*akc e D P Q U V B =
   D^alX t k*alH e (ak5 D P Q a b m) (B*alV U V a b (t+k)):=by
 rw[akc,alO,mul_sum,mul_sum]
 refine sum_congr rfl fun f _=> ?_
 split_ifs with hf
 · rw[mul_left_comm (D^aj3 a b),mul_left_comm (D^aj3 a b),als,
    ←mul_assoc (D^_) (D^_),←pow_add,Nat.sub_add_cancel (alY f hf),mul_left_comm]
 rw[alN _ _ _ hf,mul_zero,mul_zero,mul_zero]
end aaa
end
end
/- AsterTail71 -/
section
/-! Adjoined Taylor rows and a truncated scalar stream. On a shifted kernel,
a Taylor completion has determinant equal to a power of one evaluation. -/
noncomputable section
namespace aaa
open Polynomial Matrix Finset
open scoped Classical
variable{E:Type} [Field E]{m n a b k:ℕ}
def ak3(U V:Polynomial E){a b:ℕ}:Col a b→ Polynomial E:=
 Sum.elim (fun j=>U*Polynomial.X^(j:ℕ)) (fun j=>V*Polynomial.X^(j:ℕ))
def completion(U V:Polynomial E)(L:Fin k→ Polynomial E →ₗ[E] E)(a b:ℕ):
  Matrix (Fin k) (Col a b) E:=
 Matrix.of fun i j=>L i (ak3 U V j)
def akx(c:E)(i:ℕ):Polynomial E →ₗ[E] E:=
 lcoeff E i ∘ₗ taylor c
def akv(P:Polynomial E)(c:E)(k:ℕ):Matrix (Fin k) (Fin k) E:=
 Matrix.of fun i j=>(taylor c (P*Polynomial.X^(j:ℕ))).coeff i
theorem aj6(P:Polynomial E)(c:E)(k:ℕ):
  (akv P c k).det=(eval c P)^k:=by
 let L:=Matrix.of fun i j:Fin k=>(taylor c P*Polynomial.X^(j:ℕ)).coeff i
 let U:=Matrix.of fun i j:Fin k=>(taylor c (Polynomial.X^(j:ℕ):Polynomial E)).coeff i
 have hL:L.IsLowerTriangular:=by
  intro i j h
  change i.val<j.val at h
  rw[show L i j=_ from Matrix.of_apply _ _ _,coeff_mul_X_pow',ite_eq_right (by omega)]
 have hU:U.IsUpperTriangular:=by
  intro i j h
  change j.val< i.val at h
  exact coeff_eq_zero_of_natDegree_lt (by rw[natDegree_taylor,natDegree_X_pow];exact h)
 have mU (i:Fin k):U i i=1:=by
  have h:=coeff_taylor_natDegree c (Polynomial.X^(i:ℕ):Polynomial E)
  rw[natDegree_X_pow,leadingCoeff_X_pow] at h
  exact h
 have mL (i:Fin k):L i i=eval c P:=by
  dsimp only[L,Matrix.of_apply]
  rw[coeff_mul_X_pow',ite_eq_left le_rfl,Nat.sub_self,taylor_coeff_zero]
 have h:akv P c k=L*U:=by
  ext i j
  rw[Matrix.mul_apply,akv,Matrix.of_apply,taylor_mul]
  change _= ∑r:Fin k,(taylor c P*Polynomial.X^(r:ℕ)).coeff i *
   toFn k (taylor c (Polynomial.X^(j:ℕ):Polynomial E)) r
  rw[row_sum,ofFn_comp_toFn_eq_id_of_natDegree_lt
   (by rw[natDegree_taylor,natDegree_X_pow];exact j.isLt)]
 rw[h,det_mul,det_of_isLowerTriangular L hL,det_of_isUpperTriangular hU]
 simp[mL,mU]
theorem ako(L:Polynomial E →ₗ[E] E)(P:Polynomial E)(v:Fin a→E):
  ∑j:Fin a,L (P*Polynomial.X^(j:ℕ))*v j =
   L (P*Polynomial.ofFn a v):=by
 rw[ofFn_eq_sum_monomial,mul_sum,map_sum]
 apply sum_congr rfl
 intro j _
 rw[←C_mul_X_pow_eq_monomial,mul_left_comm, ←smul_eq_C_mul,map_smul,smul_eq_mul,mul_comm]
theorem akn(L:Polynomial E →ₗ[E] E)(U V:Polynomial E)
  (v:Col a b→E):
  (fun j=>L (ak3 U V j)) ⬝ᵥ v=L (U*akC v+V*alh v):=by
 rw[dotProduct,Fintype.sum_sum_type,map_add]
 exact congrArg₂ (· + ·) (ako L U (v ∘ Sum.inl)) (ako L V (v ∘ Sum.inr))
theorem akf(A B U V:Polynomial E)(L:Fin k→ Polynomial E →ₗ[E] E)
  (ha:A.natDegree+k≤a)(hb:B.natDegree+k≤b)(i j:Fin k):
  (completion U V L a b*alx A B a b k) i j =
   L i ((U*A+V*B)*Polynomial.X^(j:ℕ)):=by
 let v:=(alx A B a b k).col j
 have hA:akC v=A*Polynomial.X^(j:ℕ):=by
  change ofFn a (toFn a (A*Polynomial.X^(j:ℕ)))=_
  apply ofFn_comp_toFn_eq_id_of_natDegree_lt
  exact natDegree_mul_le.trans_lt (by rw[natDegree_X_pow];omega)
 have hB:alh v=B*Polynomial.X^(j:ℕ):=by
  change ofFn b (toFn b (B*Polynomial.X^(j:ℕ)))=_
  apply ofFn_comp_toFn_eq_id_of_natDegree_lt
  exact natDegree_mul_le.trans_lt (by rw[natDegree_X_pow];omega)
 change (fun j=>L i (ak3 U V j)) ⬝ᵥ v=_
 rw[akn,hA,hB,add_mul,mul_assoc,mul_assoc V]
theorem aky(A B U V:Polynomial E)(c:E)
  (ha:A.natDegree+k≤a)(hb:B.natDegree+k≤b):
  (completion U V (fun i:Fin k=>akx c i) a b*alx A B a b k).det =
   (eval c (U*A+V*B))^k:=by
 rw[←aj6]
 congr 1
 ext i j
 exact akf A B U V _ ha hb i j
end aaa
end
end
/- AsterStream71 -/
section
/-! A single truncated scalar series can be used in all the adjoined rows.
The alternative presentations agree on the shift kernel to every requested
Taylor order. -/
noncomputable section
namespace aaa
open Polynomial Matrix Finset
open scoped Classical
variable{E F:Type} [Field E][Field F]{m n a b k:ℕ}
def trim(n:ℕ):Polynomial E →ₗ[E] Polynomial E:=ofFn n ∘ₗ toFn n
theorem al5(P:Polynomial E){i:ℕ}(hi:i<n):
  (trim n P).coeff i=P.coeff i:=by
 rw[trim,LinearMap.comp_apply,ofFn_coeff_eq_val_of_lt _ hi]
 rfl
theorem al8(P:Polynomial E){i:ℕ}(hi:n≤ i):
  (trim n P).coeff i=0:=ofFn_coeff_eq_zero_of_ge _ hi
theorem ama(P:Polynomial E)(φ:E →+* F):
  (trim n P).map φ=trim n (P.map φ):=by
 ext i
 rw[coeff_map]
 by_cases hi:i<n
 · rw[al5 _ hi,al5 _ hi,coeff_map]
 rw[al8 _ (le_of_not_gt hi),al8 _ (le_of_not_gt hi),map_zero]
theorem al9{P:Polynomial E}(h:P.natDegree<n):
  trim n P=P:=ofFn_comp_toFn_eq_id_of_natDegree_lt h
theorem al6{P Q:Polynomial E}(h:Polynomial.X^n∣P-Q):
  trim n P=trim n Q:=by
 ext i
 by_cases hi:i<n
 · have hh:=X_pow_dvd_iff.mp h i hi
   rw[al5 _ hi,al5 _ hi]
   rwa[coeff_sub,sub_eq_zero] at hh
 rw[al8 _ (le_of_not_gt hi),al8 _ (le_of_not_gt hi)]
def stream(U V:Polynomial E)(c:E)(a b n k:ℕ):=
 completion U V (fun i:Fin k=>akx c i ∘ₗ trim n) a b
theorem alR(U V:Polynomial E)(c:E)(i:Fin k)(j:Col a b):
  stream U V c a b n k i j =
   ∑l:Fin n,akx c i (Polynomial.X^(l:ℕ))*alu U V l j:=by
 change akx c i (ofFn n (toFn n (ak3 U V j)))=_
 rw[ofFn_eq_sum_monomial,map_sum]
 apply sum_congr rfl
 intro l _
 rw[←C_mul_X_pow_eq_monomial,←smul_eq_C_mul,map_smul,smul_eq_mul,mul_comm]
 cases j<;>rfl
theorem ak4(U V:Polynomial E)(φ:E →+* F)(j:Col a b):
  (ak3 U V j).map φ=ak3 (U.map φ) (V.map φ) j:=by
 cases j<;>simp[ak3]
theorem alS(U V:Polynomial E)(c:E)(φ:E →+* F):
  (stream U V c a b n k).map φ =
   stream (U.map φ) (V.map φ) (φ c) a b n k:=by
 ext i j
 change φ ((taylor c (trim n (ak3 U V j))).coeff i) =
  (taylor (φ c) (trim n (ak3 (U.map φ) (V.map φ) j))).coeff i
 rw[←coeff_map,map_taylor,ama,ak4]
theorem akz(U V:Polynomial E)(c:E)(φ:E →+* F):
  (completion U V (fun i:Fin k=>akx c i) a b).map φ =
   completion (U.map φ) (V.map φ) (fun i=>akx (φ c) i) a b:=by
 ext i j
 change φ ((taylor c (ak3 U V j)).coeff i) =
  (taylor (φ c) (ak3 (U.map φ) (V.map φ) j)).coeff i
 rw[←coeff_map,map_taylor,ak4]
theorem alQ(A B U V G:Polynomial E)(c:E)
  (ha:A.natDegree+k≤a)(hb:B.natDegree+k≤b)
  (hz:G.natDegree+k≤n)(he:Polynomial.X^n∣U*A+V*B-G):
  (stream U V c a b n k*alx A B a b k).det=(eval c G)^k:=by
 rw[←aj6]
 congr 1
 ext i j
 rw[stream,akf _ _ _ _ _ ha hb,LinearMap.comp_apply]
 have hd:Polynomial.X^n∣(U*A+V*B)*Polynomial.X^(j:ℕ)-G*Polynomial.X^(j:ℕ):=by
  rw[←sub_mul]
  exact dvd_mul_of_dvd_left he _
 rw[al6 hd,al9 (natDegree_mul_le.trans_lt (by rw[natDegree_X_pow];omega))]
 rfl
end aaa
end
end
/- AsterCost71 -/
section
/-! The cleaned determinant has a charge of one short block per additional row. -/
noncomputable section
namespace aaa
open Matrix Polynomial Finset abk.Geometry
open scoped Classical
variable{E σ:Type} [Field E]{w:σ→ℕ}{D:MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}{d x k a b m n t c s:ℕ}
def akw(u:E)(k n:ℕ):Matrix (Fin k) (Fin n) E:=
 Matrix.of fun i j=>akx u i (Polynomial.X^(j:ℕ))
theorem alw{R S:Type} [CommRing R][CommRing S](φ:R →+* S)
  (U V:Polynomial R)(i:ℕ)(j:Col a b):
  alu (U.map φ) (V.map φ) i j=φ (alu U V i j):=by
 cases j<;>simp[alu,←coeff_map]
theorem alT(U V:Polynomial E)(u:E):
  (akw u k n).map MvPolynomial.C *
   alV (U.map MvPolynomial.C) (V.map MvPolynomial.C) a b n =
   (stream U V u a b n k).map (MvPolynomial.C (σ:=σ)):=by
 ext i j:1
 rw[Matrix.mul_apply,Matrix.map_apply,alR,map_sum]
 refine sum_congr rfl fun l _=> ?_
 rw[map_mul,alV,Matrix.of_apply,alw]
 rfl
def witness(e:(Fin m ⊕ Fin k) ≃ Col a b)
  (D:MvPolynomial σ E)(P Q:Polynomial (MvPolynomial σ E))
  (t:ℕ)(U V:Polynomial E)(u:E):=
 akc e D P Q (U.map MvPolynomial.C) (V.map MvPolynomial.C)
  ((akw u k (t+k)).map MvPolynomial.C)
theorem ame(e:(Fin m ⊕ Fin k) ≃ Col a b)
  (U V:Polynomial E)(u:E):
  D^aj3 a b*witness e D P Q t U V u =
   D^alX t k*alH e (ak5 D P Q a b m)
    ((stream U V u a b (t+k) k).map MvPolynomial.C):=by
 rw[witness,akd,alT]
theorem alr(hD:abo w c D)(U V:Polynomial E)
  (f:Fin k→Fin n)(i:Fin k)(j:Col a b):
  ajX w c 0 (f i) (index j)
   (ahE D (U.map MvPolynomial.C) (V.map MvPolynomial.C) a b f i j):=by
 rw[ahE,Matrix.of_apply,alw]
 intro h
 refine⟨?_,(hD.pow _).mul (abo.const _)⟩
 by_contra! hn
 rw[alk _ _ _ _ hn,map_zero,mul_zero] at h
 contradiction
theorem ajS.ahE(h:ajS w c s n P Q)(hD:abo w c D)
  (e:(Fin m ⊕ Fin k) ≃ Col a b)(U V:Polynomial E)(hm:m≤n)
  {r:ℕ}(f:Fin k→Fin (t+k))
  (hur:akA m+(∑i,(f i).val)≤r+aj3 a b):
  abo w (r*c+m*s)
   (alH e (alV P Q a b m)
    (aaa.ahE D (U.map MvPolynomial.C) (V.map MvPolynomial.C) a b f)):=by
 let L:Fin m ⊕ Fin k→ℕ:=Sum.elim Fin.val (fun i=>(f i).val)
 let J:Fin m ⊕ Fin k→ℕ:=Sum.elim (fun _=>s) (fun _=>0)
 refine ak7 L (fun i=>index (e i)) J ?_ ?_ ?_
 · rintro (i|i) j
   · exact h.row (i.isLt.trans_le hm) (e j)
   · exact alr hD U V f i (e j)
 · rw[Equiv.sum_comp e index,Fintype.sum_sum_type]
   exact hur
 · simp[J,Fintype.sum_sum_type]
theorem ajS.witness(h:ajS w c s n P Q)(hD:abo w c D)
  (e:(Fin m ⊕ Fin k) ≃ Col a b)(U V:Polynomial E)(u:E)
  (ha:a=x+d+k)(hb:b+d=x+k)(hm:m=2*x+k)(hd:d≤x)(hn:m≤n):
  abo w (alZ d x k t*c+m*s) (aaa.witness e D P Q t U V u):=by
 unfold aaa.witness akc
 refine abo.sum fun f _=> ?_
 split_ifs with hf
 · rw[show(∏i,((akw u k (t+k)).map (MvPolynomial.C (σ:=σ))) i (f i)) =
     MvPolynomial.C (∏i,akw u k (t+k) i (f i)) by simp[map_prod]]
   refine abo.alo ?_ _
   let l:=alX t k-∑i,(f i).val
   have hl:l+(∑i,(f i).val)=alX t k:=Nat.sub_add_cancel (alY f hf)
   have hl':l≤alZ d x k t:=by
    let g:=fun i=>(f i).val
    have hg:Function.Injective g:=fun _ _ h=>hf (Fin.ext h)
    have hs:=alU (univ.image g)
    rw[card_image_of_injective _ hg,card_univ,Fintype.card_fin,sum_image hg.injOn] at hs
    dsimp only[g] at hs
    unfold alX at hl
    unfold alZ
    have:=akB k
    omega
   have hr:akA m+(∑i,(f i).val)≤alZ d x k t-l +aj3 a b:=by
    have:=ak8 ha hb hm hd t
    omega
   have hp:=(hD.pow l).mul (h.ahE hD e U V hn f hr)
   exact hp.mono (by rw[←add_assoc,←add_mul,Nat.add_sub_of_le hl'])
 exact abo.zero
end aaa
end
end
/- AsterDefect71 -/
section
/-! A coefficient factorization handles both the square and the extended
Taylor systems. Extra rows can be left free at the cost of their number. -/
noncomputable section
namespace aaa
open Polynomial Matrix Finset abk.Geometry
open scoped Classical
variable{E σ I J U V:Type} [Field E][Fintype I][DecidableEq I]
 [Fintype J][DecidableEq J][Fintype U][Fintype V]
 {d m:ℕ}{a:σ→E}
local notation "R" => MvPolynomial σ E
theorem ala{M:Matrix I I R}(P:U→I→E)(Q:U→I→E)
  (h:∀i j,MvPolynomial.eval a (M i j)= ∑l,P l i*Q l j)
  (he:Fintype.card U+m≤Fintype.card I):
  M.det∈afE a m:=by
 let v:=(Fintype.equivFin I).symm
 let u:=(Fintype.equivFin U).symm
 rw[←det_submatrix_equiv_self v M]
 refine abk.aj0.defect (fun l i=>P (u l) (v i))
  (fun l j=>Q (u l) (v j)) (fun i j=> ?_) he
 rw[submatrix_apply,h]
 exact(Equiv.sum_comp u (fun l=>P l (v i)*Q l (v j))).symm
theorem ake(L:Polynomial E →ₗ[E] E){P:Polynomial E}
  (h:P.natDegree<d):
  L P= ∑i:Fin d,L (Polynomial.X^(i:ℕ))*P.coeff i:=by
 conv=>lhs;rw[←ofFn_comp_toFn_eq_id_of_natDegree_lt h,ofFn_eq_sum_monomial]
 rw[map_sum]
 apply sum_congr rfl
 intro i _
 rw[←C_mul_X_pow_eq_monomial, ←smul_eq_C_mul,map_smul,smul_eq_mul,mul_comm]
 rfl
theorem alj{M:Matrix I I R}(L:I→ Polynomial E →ₗ[E] E)(P:I→ Polynomial E)
  (h:∀i j,MvPolynomial.eval a (M i j)=L i (P j))
  (hp:∀j,(P j).natDegree<d)(he:d+m≤Fintype.card I):
  M.det∈afE a m:=by
 refine ala (fun (l:Fin d) i=>L i (Polynomial.X^(l:ℕ)))
  (fun l j=>(P j).coeff l) (fun i j=> ?_) (by rwa[Fintype.card_fin])
 rw[h]
 exact ake _ (hp _)
theorem alI(e:(I ⊕ J) ≃ V){M:Matrix I V R}(N:Matrix J V R)
  (L:I→ Polynomial E →ₗ[E] E)(P:V→ Polynomial E)
  (h:∀i j,MvPolynomial.eval a (M i j)=L i (P j))
  (hp:∀j,(P j).natDegree<d)(he:d+m≤Fintype.card I):
  alH e M N∈afE a m:=by
 let A:Fin d ⊕ J→I ⊕ J→E:=Sum.elim
  (fun l=>Sum.elim (fun i=>L i (Polynomial.X^(l:ℕ))) (fun _=>0))
  (fun l=>Sum.elim (fun _=>0) (fun j=>if l=j then 1 else 0))
 let B:Fin d ⊕ J→I ⊕ J→E:=Sum.elim (fun l j=>(P (e j)).coeff l)
  (fun i j=>MvPolynomial.eval a (N i (e j)))
 refine ala A B (fun i j=> ?_) (by simp only[Fintype.card_sum,Fintype.card_fin];omega)
 cases i with
 | inl i=>
  change MvPolynomial.eval a (M i (e j))=_
  rw[h,Fintype.sum_sum_type]
  simp only[A,B,Sum.elim_inl,Sum.elim_inr,zero_mul,sum_const_zero,add_zero]
  exact ake _ (hp _)
 | inr i=>
  change MvPolynomial.eval a (N i (e j))=_
  simp[A,B,Fintype.sum_sum_type,ite_mul]
theorem alL(e:(I ⊕ J) ≃ V){M:Matrix I V R}{N:Matrix J V R}
  (L:I→ Polynomial E →ₗ[E] E)(W:J→ Polynomial E →ₗ[E] E)(P:V→ Polynomial E)
  (h:∀i j,MvPolynomial.eval a (M i j)=L i (P j))
  (hw:∀i j,MvPolynomial.eval a (N i j)=W i (P j))
  (hp:∀j,(P j).natDegree<d)(he:d+m≤Fintype.card I+Fintype.card J):
  alH e M N∈afE a m:=by
 refine alj (Sum.elim L W) (P ∘ e) (fun i j=> ?_) (fun j=>hp _)
  (by rwa[Fintype.card_sum])
 cases i with
 | inl i=>exact h i _
 | inr i=>exact hw i _
end aaa
end
end
/- AsterOrder71 -/
section
/-! Rank defects of the square and rectangular systems, including the full
additional order at a miss. -/
noncomputable section
namespace aaa
open Polynomial Matrix Finset abk.Geometry
open scoped Classical
variable{E σ:Type} [Field E]{m n a b k d r:ℕ}{s:σ→E}
variable{D:MvPolynomial σ E}{V W:Polynomial (MvPolynomial σ E)}{P Q H:Polynomial E}
def aki(c:E)(H:Polynomial E)(i:ℕ):Polynomial E →ₗ[E] E:=
 c^i•(lcoeff E i ∘ₗ LinearMap.mulLeft E H)
structure Short(P Q:Polynomial E) (a b d:ℕ):Prop where
 left:P.natDegree+a≤d
 right:Q.natDegree+b≤d
theorem Short.bound(h:Short P Q a b d)(j:Col a b):
  (ak3 P Q j).natDegree<d:=by
 cases j with
 | inl j=>
  change (P*Polynomial.X^(j:ℕ)).natDegree<_
  exact natDegree_mul_le.trans_lt (by rw[natDegree_X_pow];have:=h.left;omega)
 | inr j=>
  change (Q*Polynomial.X^(j:ℕ)).natDegree<_
  exact natDegree_mul_le.trans_lt (by rw[natDegree_X_pow];have:=h.right;omega)
namespace Trace
theorem factors(h:ajW (MvPolynomial.eval s) D V W (H*P) (H*Q) n)
  {i:ℕ}(hi:i<n)(j:Col a b):
  MvPolynomial.eval s (D^index j*alu V W i j) =
   aki (MvPolynomial.eval s D) H i (ak3 P Q j):=by
 rw[h.row hi]
 cases j with
 | inl j=>
  change _*((H*P)*Polynomial.X^(j:ℕ)).coeff i =
   _*(H*(P*Polynomial.X^(j:ℕ))).coeff i
  rw[mul_assoc]
 | inr j=>
  change _*((H*Q)*Polynomial.X^(j:ℕ)).coeff i =
   _*(H*(Q*Polynomial.X^(j:ℕ))).coeff i
  rw[mul_assoc]
theorem alF(h:ajW (MvPolynomial.eval s) D V W (H*P) (H*Q) n)
  (hn:a+b≤n)(hd:Short P Q a b d)(he:d+r≤a+b):
  (square V W a b).det∈afE s r:=by
 have hne:MvPolynomial.eval s (∏j:Col a b,D^index j)≠0:=by
  rw[map_prod]
  exact prod_ne_zero_iff.mpr fun i _=>by rw[map_pow];exact pow_ne_zero _ h.unit
 apply abk.aj0.cancel hne
 rw[←akg]
 refine alj (fun i=>aki (MvPolynomial.eval s D) H (finSumFinEquiv i))
  (ak3 P Q) (fun i j=>factors h ((finSumFinEquiv i).isLt.trans_le hn) _)
  hd.bound (by simpa using he)
theorem alM(h:ajW (MvPolynomial.eval s) D V W (H*P) (H*Q) n)
  (hn:m≤n)(hd:Short P Q a b d)(he:d+r≤ m)
  (e:(Fin m ⊕ Fin k) ≃ Col a b)(N:Matrix (Fin k) (Col a b) (MvPolynomial σ E)):
  alH e (ak5 D V W a b m) N∈afE s r:=by
 refine alI e N (fun i=>aki (MvPolynomial.eval s D) H i)
  (ak3 P Q) (fun i j=>factors h (i.isLt.trans_le hn) _) hd.bound ?_
 simpa using he
theorem akP(h:ajW (MvPolynomial.eval s) D V W (H*P) (H*Q) n)
  (hn:m≤n)(hd:Short P Q a b d)(he:d+r≤ m+k)
  (e:(Fin m ⊕ Fin k) ≃ Col a b)(c:E):
  alH e (ak5 D V W a b m)
   ((completion P Q (fun i:Fin k=>akx c i) a b).map MvPolynomial.C) ∈
    afE s r:=by
 refine alL e (fun i=>aki (MvPolynomial.eval s D) H i)
  (fun i=>akx c i) (ak3 P Q) (fun i j=>factors h (i.isLt.trans_le hn) _)
  (fun i j=> ?_) hd.bound (by simpa using he)
 rw[Matrix.map_apply,MvPolynomial.eval_C]
 rfl
end Trace
end aaa
end
end
/- AsterCommon71 -/
section
/-! Matching row completions on a prime suffices for a local order bound. -/
noncomputable section
namespace aaa
open Matrix Polynomial Finset abk.Geometry
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{D:MvPolynomial σ E}
 {P Q:Polynomial (MvPolynomial σ E)}{V W A B:Polynomial F}
 {d x k a b m n t r:ℕ}{s:σ→E}
 {φ:MvPolynomial σ E →+* F}{ρ:E →+* F}
 {e:(Fin m ⊕ Fin k) ≃ Col a b}
def ajV(φ:MvPolynomial σ E →+* F)(s:σ→E)(n:ℕ)
  (P:MvPolynomial σ E):Prop:=
 P∈RingHom.ker φ⊔afE s n
theorem ajV.cancel{p q:MvPolynomial σ E}(h:ajV φ s n (q*p))
  (hu:MvPolynomial.eval s q≠0):ajV φ s n p:=by
 induction n with
 | zero=>
  apply Ideal.mem_sup_right
  exact aku.mpr fun i hi=>(Nat.not_lt_zero _ hi).elim
 | succ n ih=>
  have h₀:=ih ((sup_le_sup_left (al0 s (Nat.le_succ n)) _) h)
  have hv:MvPolynomial.C (MvPolynomial.eval s q)-q∈afE s 1:=by
   rw[afF,MvPolynomial.aeval_eq_eval,map_sub,MvPolynomial.eval_C,sub_self]
  obtain⟨u,hu',v,hv',he⟩:=Submodule.mem_sup.mp h₀
  have h₁:ajV φ s (n+1) (p*(MvPolynomial.C (MvPolynomial.eval s q)-q)):=by
   rw[←he,add_mul]
   exact Submodule.mem_sup.mpr
    ⟨_,Ideal.mul_mem_right _ _ hu',_,al1 hv' hv,rfl⟩
  have h₂:=Ideal.mul_mem_left (RingHom.ker φ⊔afE s (n+1))
   (MvPolynomial.C ((MvPolynomial.eval s q)⁻¹)) (Ideal.add_mem _ h₁ h)
  rwa[mul_comm p,sub_mul,sub_add_cancel,←mul_assoc,←map_mul,inv_mul_cancel₀ hu,
   map_one,one_mul] at h₂
theorem akZ{p q:MvPolynomial σ E}
  (he:φ p=φ q)(h:q∈afE s n):ajV φ s n p:=by
 have hh:p-q∈RingHom.ker φ:=by rw[RingHom.mem_ker,map_sub,he,sub_self]
 exact Submodule.mem_sup.mpr ⟨_,hh,_,h,sub_add_cancel _ _⟩
structure Common(φ:MvPolynomial σ E →+* F) (ρ:E →+* F)
  (e:(Fin m ⊕ Fin k) ≃ Col a b)(D:MvPolynomial σ E)
  (P Q:Polynomial (MvPolynomial σ E))(A B:Polynomial F) where
 coeff:∀y,φ (MvPolynomial.C y)=ρ y
 unit:φ D≠0
 aj7:A.natDegree+k≤a
 aj8:B.natDegree+k≤b
 c:F
 ne:c≠0
 mul:∀N:Matrix (Fin k) (Col a b) E,
  φ (alH e (ak5 D P Q a b m) (N.map MvPolynomial.C)) =
   c*(N.map ρ*alx A B a b k).det
theorem Primitive.common(p:Primitive V W d x n)
  (hφ:∀y,φ (MvPolynomial.C y)=ρ y)
  (h:ajW φ D P Q V W r)
  (hv:¬Polynomial.X∣V)(ha:a=x+d+k)(hb:b+d=x+k)
  (hm:m=2*x+k)(hp:m≤n)(hr:m≤r)(hk:0<k)
  (e:(Fin m ⊕ Fin k) ≃ Col a b):
  Nonempty (Common φ ρ e D P Q p.A p.B):=by
 obtain⟨c,hc,H⟩:=p.akY hv ha hb hm hp hk e
 let g:= ∏i:Fin m,(φ D)^i.val
 have hg:g≠0:=prod_ne_zero_iff.mpr fun i _=>pow_ne_zero _ h.unit
 refine⟨⟨hφ,h.unit,by have:=p.aj7;omega,by have:=p.aj8;omega,
  g*c,mul_ne_zero hg hc,fun N=> ?_⟩⟩
 have hmap:(N.map (MvPolynomial.C (σ:=σ))).map φ=N.map ρ:=
  Matrix.ext fun i j=>hφ _
 rw[h.alJ hr,hmap,H,←mul_assoc]
namespace Common
variable(h:Common φ ρ e D P Q A B)
include h in
theorem jet(U V:Polynomial E)(u:E):
  φ (alH e (ak5 D P Q a b m)
   ((completion U V (fun i:Fin k=>akx u i) a b).map MvPolynomial.C)) =
   h.c*(eval (ρ u) (U.map ρ*A+V.map ρ*B))^k:=by
 rw[h.mul,akz,aky _ _ _ _ _ h.aj7 h.aj8]
include h in
theorem value(U V:Polynomial E)(u:E)(G:Polynomial F)
  (hg:G.natDegree≤t)
  (hv:Polynomial.X^(t+k)∣U.map ρ*A+V.map ρ*B-G):
  φ (D^aj3 a b*witness e D P Q t U V u) =
   (φ D)^alX t k*(h.c*(eval (ρ u) G)^k):=by
 rw[ame,map_mul,map_pow,h.mul,alS,
  alQ _ _ _ _ G _ h.aj7 h.aj8 (Nat.add_le_add_right hg _) hv]
include h in
theorem proper(U V:Polynomial E)(u:E)(G:Polynomial F)
  (hg:G.natDegree≤t)(hne:eval (ρ u) G≠0)
  (hv:Polynomial.X^(t+k)∣U.map ρ*A+V.map ρ*B-G):
  φ (witness e D P Q t U V u)≠0:=by
 intro hh
 have he:=h.value U V u G hg hv
 rw[map_mul,hh,mul_zero] at he
 exact mul_ne_zero (pow_ne_zero _ h.unit)
  (mul_ne_zero h.ne (pow_ne_zero _ hne)) he.symm
include h in
theorem aj1 (U V L M H : Polynomial E) (u : E) (G : Polynomial F)
    (hg : G.natDegree ≤ t)
    (hv : Polynomial.X^(t+k) ∣ U.map ρ*A+V.map ρ*B-G)
    (hz : ajW (MvPolynomial.eval s) D P Q (H*L) (H*M) n)
    (hn : m ≤ n) (hd : Short L M a b d) (he : d+r ≤ m+k)
    {l : E} (hl : l ≠ 0)
    (ha : eval (ρ u) (L.map ρ*A+M.map ρ*B) = ρ l * eval (ρ u) G) :
    ajV φ s r (witness e D P Q t U V u) := by
  apply ajV.cancel (q:=MvPolynomial.C (l^k)*D^aj3 a b) _
    (by rw [map_mul,MvPolynomial.eval_C,map_pow]
        exact mul_ne_zero (pow_ne_zero _ hl) (pow_ne_zero _ hz.unit))
  rw [mul_assoc]
  refine akZ ?_ (Ideal.mul_mem_left _ (D^alX t k)
    (Trace.akP hz hn hd he e u))
  rw [map_mul,h.coeff,h.value U V u G hg hv,map_mul,map_pow,h.jet,ha,map_pow,mul_pow]
  ring
end Common
theorem amd{L M H:Polynomial E}(U V:Polynomial E)(u:E)
  (hz:ajW (MvPolynomial.eval s) D P Q (H*L) (H*M) n)
  (hn:m≤n)(hd:Short L M a b d)(he:d+r≤ m):
  witness e D P Q t U V u∈afE s r:=by
 apply abk.aj0.cancel (B:=D^aj3 a b)
  (by rw[map_pow];exact pow_ne_zero _ hz.unit)
 rw[ame]
 exact Ideal.mul_mem_left _ _ (Trace.alM hz hn hd he e _)
end aaa
end
end
/- AsterTransfer71 -/
section
/-! The short scalar series in the recovered basis can be formed by taking
an arbitrary finite jet of the inverse of the full grid locator. -/
noncomputable section
namespace aaa
open Polynomial Finset
open scoped Classical
variable{E F J:Type} [Field E][Field F][Fintype J][DecidableEq J]{x w:J→E}
 {s:Finset J}{D n t k:ℕ}{ρ:E →+* F}{A B:Polynomial F}
theorem akK(ρ:E →+* F):
  (akH x s).map ρ=akH (ρ ∘ x) s:=by
 rw[akH,akH,Polynomial.map_prod]
 exact prod_congr rfl fun i _=>by rw[Polynomial.map_sub,Polynomial.map_X,
  Polynomial.map_C,Function.comp_apply]
theorem akL(hx:∀i,x i≠0)(n:ℕ):
  ∃H:Polynomial E,Polynomial.X^n∣H*akH x univ-1:=by
 have h0:¬ Polynomial.X∣akH x univ:=by
  intro h
  obtain⟨G,hY⟩:=h
  have hn:eval 0 (akH x univ)≠0:=by
   rw[akH,eval_prod]
   exact prod_ne_zero_iff.mpr fun i _=>by rw[eval_sub,eval_X,eval_C,zero_sub];exact neg_ne_zero.mpr (hx _)
  exact hn (by rw[hY,eval_mul,eval_X,zero_mul])
 have h:IsCoprime (Polynomial.X^n) (akH x univ):=
  ((prime_X.irreducible.isCoprime_or_dvd _).resolve_right h0).pow_left
 obtain⟨U,H,he⟩:=h
 refine⟨H,-U,?_⟩
 linear_combination he
namespace Duo
def akm(g:Duo x w s D)(i:J)(P Q:Polynomial E):=
 C (eval (x i) g.Q)*(P*g.S-Q*g.R)+C (eval (x i) g.S)*(g.P*Q-g.Q*P)
namespace Residual
variable{d:Duo x w univ D}{g:Duo x w s D}(h:d.Residual g ρ A B t)
def scalar(i:J):Polynomial F:=
 C (ρ (eval (x i) g.Q))*h.L+C (ρ (eval (x i) g.S))*h.M
theorem alp(i:J):(h.scalar i).natDegree≤t:=
 (natDegree_add_le ..).trans (max_le ((natDegree_C_mul_le ..).trans h.aka)
  ((natDegree_C_mul_le ..).trans h.akb))
theorem aj2(i:J):
  eval (ρ (x i)) (d.akT ρ A B) =
   ρ (eval (x i) (akH x sᶜ))*eval (ρ (x i)) (h.scalar i):=by
 rw[h.den,eval_mul,←akK,eval_map_apply,scalar,eval_add,eval_add,eval_mul,eval_mul,
  eval_mul,eval_mul,eval_C,eval_C,eval_map_apply,eval_map_apply]
 ring
theorem akE{i:J}(hi:i∈s):eval (ρ (x i)) (h.scalar i)≠0:=by
 intro he
 exact h.agI i hi (by rw[h.aj2 i,he,mul_zero])
theorem identity(i:J):
  (g.akm i d.P d.Q).map ρ*A+(g.akm i d.R d.S).map ρ*B =
   (akH x univ).map ρ*h.scalar i:=by
 have hg:(akH x univ).map ρ =
   akH (ρ ∘ x) sᶜ*(g.P.map ρ*g.S.map ρ-g.Q.map ρ*g.R.map ρ):=by
  rw[←Polynomial.map_mul,←Polynomial.map_mul,←Polynomial.map_sub,g.det,
   ←akK,←Polynomial.map_mul]
  congr 1
  unfold akH
  rw[mul_comm,prod_mul_prod_compl]
 have hp:d.P.map ρ*A+d.R.map ρ*B=_:=h.num
 have hq:d.Q.map ρ*A+d.S.map ρ*B=_:=h.den
 rw[hg,scalar]
 simp only[akm,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_C]
 linear_combination
  (C (ρ (eval (x i) g.Q))*g.S.map ρ-C (ρ (eval (x i) g.S))*g.Q.map ρ)*hp +
  (C (ρ (eval (x i) g.S))*g.P.map ρ-C (ρ (eval (x i) g.Q))*g.R.map ρ)*hq
theorem akM(hx:∀i,x i≠0)(i:J)(n:ℕ):
  ∃U V:Polynomial E,Polynomial.X^n∣U.map ρ*A+V.map ρ*B-h.scalar i:=by
 obtain⟨H,T,hT⟩:=akL hx n
 refine⟨H*g.akm i d.P d.Q,H*g.akm i d.R d.S,T.map ρ*h.scalar i,?_⟩
 rw[Polynomial.map_mul,Polynomial.map_mul,mul_assoc,mul_assoc,←mul_add,h.identity,
  ←mul_assoc,←sub_one_mul,←Polynomial.map_mul,←Polynomial.map_one ρ,
  ←Polynomial.map_sub,hT,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,mul_assoc]
end Residual
end Duo
end aaa
end
end
/- AsterLive71 -/
section
/-! The shifted interpolation basis provides the short column factors,
and the true locator provides a matching minor at every miss. -/
noncomputable section
namespace aaa
open Matrix Polynomial Finset abk.Geometry ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{E F σ:Type} [Field E][Field F]
 {f:Family}{b:f.Basis}{z:K}{ι:K →+* E}{u:E}
 {ρ:E →+* F}{s:Finset I}{g:Duo P1.node f.r s 132080}
 {D:MvPolynomial σ E}{V W:Polynomial (MvPolynomial σ E)}
 {j:σ→E}{A B:Polynomial F}{n t y a k m:ℕ}
theorem aj5{D:MvPolynomial σ E}{V W:Polynomial (MvPolynomial σ E)}
  {H L M:Polynomial E}{j:σ→E}{n y d δ:ℕ}
  (h:ajW (MvPolynomial.eval j) D V W (H*L) (H*M) n)
  (hn:2*y≤n)(hd:d≤δ)(hy:δ≤y)
  (hs:Short L M (y+d) (y-d) (y+δ)):
  (aaa.square V W (y+d) (y-d)).det∈afE j (y-δ):=by
 exact Trace.alF h (by omega) hs (by omega)
namespace Family.Basis
def ajY(b:f.Basis)(ι:K →+* E)(u:E)(D:MvPolynomial σ E)
  (V W:Polynomial (MvPolynomial σ E))(n:ℕ)(z:K)(j:σ→E):Prop:=
 ajW (MvPolynomial.eval j) D V W
  (translate ι u (b.P-f.g z*b.Q)) (translate ι u (b.R-f.g z*b.S)) n
theorem ajY.present(h:b.ajY ι u D V W n z j)(l:b.ajU z):
  ajW (MvPolynomial.eval j) D V W
   (translate ι u (f.aks z)*translate ι u l.M)
   (translate ι u (f.aks z)*translate ι u (-l.L)) n:=by
 rw[←al4,←al4,←l.alA,←l.alB]
 exact h
theorem ajU.short(l:b.ajU z)(ι:K →+* E)(u:E)(hy:b.d≤y):
  Short (translate ι u l.M) (translate ι u (-l.L)) (y+b.d) (y-b.d) (y+18836):=by
 constructor
 · rw[al2]
   have:=l.akr
   omega
 rw[al2,natDegree_neg]
 have:=l.akq
 omega
theorem ajY.square(h:b.ajY ι u D V W n z j)(hz:z∈f.aaR)
  {δ:ℕ}(hδ:18836=δ)(hy:δ≤y)(hn:2*y≤n):
  (aaa.square V W (y+b.d) (y-b.d)).det∈afE j (y-δ):=by
 let l:b.ajU z:=Classical.choice (b.akh hz)
 have hb:b.d≤δ:=b.range.trans_eq hδ
 have hd:=hb.trans hy
 have hs:=l.short ι u hd
 rw[hδ] at hs
 exact aj5 (ajY.present h l) hn hb hy hs
theorem ajU.matched(l:b.ajU z)
  (r:(b.shift ι u).Residual (g.shift ι u) ρ A B t)
  {i:I}(hi:i∈s)(hm:i∈f.akR z):
  ∃c:E,c≠0 ∧
   eval (ρ (ak0 ι u i)) ((translate ι u l.M).map ρ*A+(translate ι u (-l.L)).map ρ*B) =
    ρ c*eval (ρ (ak0 ι u i)) (r.scalar i):=by
 obtain⟨c,hc,hM,hL⟩:=l.akQ hm
 have hne:eval (ak0 ι u i) (akH (ak0 ι u) sᶜ)≠0:=by
  intro he
  exact(mem_compl.mp ((akJ _ _ (ak1 ι u) _).mp he)) hi
 refine⟨ι c*eval (ak0 ι u i) (akH (ak0 ι u) sᶜ),
  mul_ne_zero ((map_ne_zero_iff ι ι.injective).mpr hc) hne,?_⟩
 rw[map_mul,mul_assoc]
 refine Eq.trans ?_ (congrArg (ρ (ι c) * ·) (r.aj2 i))
 change _=ρ (ι c)*eval (ρ (ak0 ι u i))
  ((translate ι u b.Q).map ρ*A+(translate ι u b.S).map ρ*B)
 simp only[eval_add,eval_mul,eval_map_apply,ak0,al3,eval_neg,hM,hL,map_mul]
 ring
end Family.Basis
end aaa
end
end
/- AsterGeneric71 -/
section
/-! At a moving generic value the first coefficients of both streams are
nonzero. The grid locator is a unit at the common center. -/
noncomputable section
namespace aaa
open Polynomial Finset ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{E F σ:Type} [Field E][Field F]{f:Family}{b:f.Basis}
 {ι:K →+* E}{u:E}{ρ:E →+* F}{v:F}
 {D:MvPolynomial σ E}{P Q:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{V W:Polynomial F}{n t y x:ℕ}
theorem akX{P Q:Polynomial E}(h:∀c,v≠ρ c)
  (hp:eval 0 Q=0→eval 0 P≠0)
  (hv:eval 0 V=eval 0 (P.map ρ)-v*eval 0 (Q.map ρ)):
  ¬ Polynomial.X∣V:=by
 intro hd
 obtain⟨G,hG⟩:=hd
 rw[hG,eval_mul,eval_X,zero_mul] at hv
 have h₀ (U:Polynomial E):eval 0 (U.map ρ)=ρ (eval 0 U):=by
  simpa only[map_zero] using eval_map_apply (p:=U) ρ 0
 rw[h₀,h₀] at hv
 by_cases hq:eval 0 Q=0
 · rw[hq,map_zero,mul_zero,sub_zero] at hv
   exact(map_ne_zero_iff ρ ρ.injective).mpr (hp hq) hv.symm
 apply h (eval 0 P/eval 0 Q)
 rw[map_div₀,eq_div_iff ((map_ne_zero_iff ρ ρ.injective).mpr hq)]
 exact(sub_eq_zero.mp hv.symm).symm
structure Generic(b:f.Basis) (ι:K →+* E) (u:E)
  (φ:MvPolynomial σ E →+* F)(ρ:E →+* F)
  (D:MvPolynomial σ E)(P Q:Polynomial (MvPolynomial σ E))
  (V W:Polynomial F)(v:F)(n:ℕ):Prop where
 coeff:∀y,φ (MvPolynomial.C y)=ρ y
 ae6:∀i,ak0 ι u i≠0
 agu:∀c,v≠ρ c
 ak6:ajW φ D P Q V W n
 left:eval 0 V=eval 0 ((b.shift ι u).P.map ρ)-v*eval 0 ((b.shift ι u).Q.map ρ)
 right:eval 0 W=eval 0 ((b.shift ι u).R.map ρ)-v*eval 0 ((b.shift ι u).S.map ρ)
namespace Generic
variable(h:Generic b ι u φ ρ D P Q V W v n)
include h in
theorem akF:¬ Polynomial.X∣V:=by
 refine akX h.agu ?_ h.left
 intro hq hp
 have H:=(b.shift ι u).amb h.ae6
 apply H
 rw[hp,hq,zero_mul,zero_mul,sub_zero]
include h in
theorem akG:¬ Polynomial.X∣W:=by
 refine akX h.agu ?_ h.right
 intro hs hr
 have H:=(b.shift ι u).amb h.ae6
 apply H
 rw[hs,hr,mul_zero,mul_zero,sub_zero]
end Generic
end aaa
end
end
/- AsterWitness71 -/
section
/-! A rectangular witness valid simultaneously for all weight assignments
and all samples. -/
noncomputable section
namespace aaa
open Polynomial Finset abk.Geometry ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{E F σ:Type} [Field E][Field F]
 {f:Family}{b:f.Basis}{z:K}{ι:K →+* E}{u:E}
 {ρ:E →+* F}{s:Finset I}{g:Duo P1.node f.r s 132080}
 {D:MvPolynomial σ E}{V W:Polynomial (MvPolynomial σ E)}
 {φ:MvPolynomial σ E →+* F}{A B:Polynomial F}{n t y x:ℕ}
def Cost(D:MvPolynomial σ E)(V W:Polynomial (MvPolynomial σ E))
  (n r:ℕ)(P:MvPolynomial σ E):Prop:=
 ∀(w:σ→ℕ) (c:ℕ),abo w c D→ajS w c c n V W→abo w (r*c) P
theorem alC{d:ℕ}(hd:d≤x)(hn:2*x≤n):
  Cost D V W n (x*x-d*d+2*x) (square V W (x+d) (x-d)).det:=by
 intro w c _ h
 rw[add_mul]
 exact h.square hd hn
namespace Family.Basis
/-- Extra hits lower the degree of the two locator coefficients. We only
need a bounded fraction of the improvement in the rectangular minor. -/
def aln(b:f.Basis)(z:K):ℕ:=
 min (18836-b.d) (min 5000 ((f.akt z).card-178276))
def akp(b:f.Basis)(z:K):=18836-b.aln z
theorem alz(b:f.Basis)(hz:z∈f.aaR)(ι:K →+* E)(u:E)
  (hy:b.d≤y):
  ∃l:b.ajU z,Short (translate ι u l.M) (translate ι u (-l.L))
   (y+b.d) (y-b.d) (y+b.akp z):=by
 have hmass:178276≤(f.akt z).card:=f.mass z hz
 have hmiss:(f.akO z).natDegree+(f.akt z).card=262144:=by
  rw[Family.akO,akI,Family.akR,card_compl,IRSProfile.card_index]
  have h:(f.akt z).card≤262144:=by rw[←IRSProfile.card_index];exact card_le_univ _
  omega
 have hfit:Fit 132080 (215948-b.aln z) (f.g z*f.akO z) (f.akO z):=by
  have hd:=b.aj9 hz
  unfold aln
  exact⟨natDegree_mul_le.trans (by omega),.inr (by omega)⟩
 obtain⟨L,M,hL,hM,hp,hq⟩:=b.solve P1.node.injective (f.akl z) hfit
 have hL':Small b.a 215948 L:=hL.imp_right (fun h=>h.trans (Nat.sub_le ..))
 have hM':Small b.b 215948 M:=hM.imp_right (fun h=>h.trans (Nat.sub_le ..))
 let l:b.ajU z:=⟨L,M,hL',hM',hp,hq⟩
 refine⟨l,?_,?_⟩
 · rw[al2]
   dsimp only[l,akp]
   have:=b.ali
   have hr:=b.range
   unfold Small at hM
   have hs:b.aln z≤18836-b.d:=min_le_left ..
   generalize b.aln z=k at hs hM ⊢
   rcases hM with e|e
   · rw[e,natDegree_zero];omega
   omega
 · rw[al2,natDegree_neg]
   dsimp only[l,akp]
   have:=b.akD
   unfold Small at hL
   have hs:b.aln z≤18836-b.d:=min_le_left ..
   generalize b.aln z=k at hs hL ⊢
   rcases hL with e|e
   · rw[e,natDegree_zero];omega
   omega
theorem ale
  (r:(b.shift ι u).Residual (g.shift ι u) ρ A B t)
  (hnz:∀i,ak0 ι u i≠0)
  (hx:b.d≤x)(hxy:x<y)(hy:18836≤y)(hn:2*y≤n)
  (e:(Fin (x+y) ⊕ Fin (y-x)) ≃ Col (y+b.d) (y-b.d))
  (h:Common φ ρ e D V W A B){i:I}(hi:i∈s):
  ∃P,φ P≠0∧Cost D V W n (x*x-b.d*b.d+2*x+(y-x)*(t+1)) P ∧
   ∀z∈f.aaR, ∀j,b.ajY ι u D V W n z j →
    ajV φ j (if i∈f.akt z then x-b.akp z else y-b.akp z) P:=by
 obtain⟨L,M,hLM⟩:=r.akM hnz i (t+(y-x))
 let v:=ak0 ι u i
 have hd:b.d≤y:=hx.trans hxy.le
 refine⟨witness e D V W t L M v,h.proper _ _ _ _ (r.alp i) (r.akE hi) hLM,
  ?_,fun z hz j hj=> ?_⟩
 · intro w c hD hB
   have hw:=hB.witness hD e L M v (d:=b.d) (x:=x) (t:=t)
    (by omega) (by omega) (by omega) hx (by omega)
   rw[←add_mul] at hw
   have he:alZ b.d x (y-x) t+(x+y)=x*x-b.d*b.d+2*x+(y-x)*(t+1):=by
    rw[alZ,mul_add (y-x) t 1,mul_one]
    omega
   rwa[he] at hw
 obtain⟨l,ht⟩:=b.alz hz ι u hd
 have hy0:b.akp z≤y:=(Nat.sub_le ..).trans hy
 have hh:=hj.present l
 generalize hδ:b.akp z=δ at ht hy0 ⊢
 split_ifs with hm
 · apply Ideal.mem_sup_right
   by_cases hl:δ≤x
   · exact amd L M v hh (by omega) ht (by omega)
   rw[show x-δ=0 by omega]
   exact aku.mpr fun _ h'=>(Nat.not_lt_zero _ h').elim
 have hm':i∈f.akR z:=mem_compl.mpr hm
 obtain⟨c,hc,hvalue⟩:=l.matched r hi hm'
 exact h.aj1 L M _ _ _ v _ (r.alp i) hLM hh (by omega) ht (by omega) hc hvalue
end Family.Basis
end aaa
end
end
end
