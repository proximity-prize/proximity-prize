import ProximityPrize.SubmissionLower.LegacyPart122
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import ArkLib.Data.CodingTheory.HiddenDerivative.Parameters.FirstOrder.AgreementCounting
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option linter.all false
set_option Elab.async false
section GroupLegacyPart123
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.Square
open Polynomial Finset Module
open scoped Polynomial Classical
variable{F:Type*} [Field F]
variable{a d e H n:ℕ}{s:Finset F}
local notation "Bi" => Polynomial (Polynomial F)
variable{R:Polynomial (Polynomial F)}
theorem lMh(R:Bi)(hR:narrow R H)(L:F[X] →ₗ[F] F):
  ∃p:F[X],p.natDegree≤H∧ ∀z:F,eval z p=L (R.map (evalRingHom z)):=by
 refine⟨∑i∈R.support,R.coeff i*C (L (Polynomial.X^i)), ?_, ?_⟩
 · exact natDegree_sum_le_of_forall_le _ _ fun i _=>
    (natDegree_mul_C_le _ _).trans (hR i)
 intro z
 have he:R.map (evalRingHom z)= ∑i∈R.support,eval z (R.coeff i)•Polynomial.X^i:=by
  conv_lhs=>rw[R.as_sum_support_C_mul_X_pow]
  change (mapRingHom (evalRingHom z)) _=_
  rw[map_sum]
  refine sum_congr rfl fun i _=> ?_
  simp only[coe_mapRingHom,C_mul',Polynomial.map_smul,Polynomial.map_pow,map_X]
  rfl
 rw[eval_finsetSum,he,map_sum]
 exact sum_congr rfl fun i _=>by simp
end abk.Square
end
end
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.a6J
open Geometry Polynomial Finset Module PolynomialDifferential ReedSolomon ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark abk.Protocol
open scoped Polynomial Classical
variable{u:dNw}{f:a5j}{s:Finset K}{b a j:ℕ}
variable{H B:ℕ}
variable{g:a5j}
open abk.Square
local notation "BK" => Polynomial (Polynomial K)
abbrev atS(R:BK) (z:K):K[X]:=R.map (evalRingHom z)
theorem lKL{R:Polynomial (Polynomial K)}(hr:narrow R H):
  low s (atS R) H:=by
 intro L
 obtain⟨p,hp,he⟩:=lMh R hr L
 exact⟨p,hp,fun z _=>he z⟩
end abk.a5m.a6J
end
end
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.cfN
open MvPolynomial Finset Module ProximityPrize.Benchmark abk.Protocol
open scoped Polynomial Classical
variable{u:dNw}{f g:a5j}{s:Finset K}
variable{ν:Type} [Fintype ν]{w:ν→ℕ}{a b d t h n:ℕ}
abbrev dNt:=MvPolynomial (Fin 2) K
abbrev dNu:=MvPolynomial (Fin 3) K
def below(w:ν→ℕ):Set (ν →₀ ℕ):={j | ∀i,j i≤w i}
def bhC(w:ν→ℕ): ↥(below w) ≃ ((i:ν)→Fin (w i+1)) where
 toFun j i:=⟨j.val i,Nat.lt_succ_of_le (j.property i)⟩
 invFun a:=⟨Finsupp.equivFunOnFinite.symm fun i=>(a i).val,
  fun i=>by simp;exact Nat.le_of_lt_succ (a i).isLt⟩
 left_inv j:=by ext;simp
 right_inv a:=by ext;simp
def space(w:ν→ℕ):=restrictSupport K (below w)
instance a7D:Module.Finite K (space w):=by
 let _:=Fintype.ofEquiv _ (bhC w).symm
 exact Module.Finite.of_basis (basisRestrictSupport K (below w))
theorem dimension(w:ν→ℕ):finrank K (space w)= ∏i,(w i+1):=by
 let _:=Fintype.ofEquiv _ (bhC w).symm
 unfold space
 rw[finrank_eq_card_basis (basisRestrictSupport K (below w)),Fintype.card_congr (bhC w),
  Fintype.card_pi]
 simp only[Fintype.card_fin]
omit [Fintype ν] in
theorem lKo(r:MvPolynomial ν K):r∈space w↔ ∀i,degreeOf i r≤w i:=by
 rw[space,mem_restrictSupport_iff]
 constructor
 · intro h i;exact degreeOf_le_iff.mpr fun j hj=>h hj i
 intro h j hj i
 exact degreeOf_le_iff.mp (h i) j hj
def bd2(a b:ℕ):Fin 2→ℕ:= ![a,b]
def bd3(d a b:ℕ):Fin 3→ℕ:= ![d,a,b]
theorem lMF(a b:ℕ):finrank K (space (bd2 a b))=(a+1)*(b+1):=by
 simp[dimension,bd2,Fin.prod_univ_succ]
theorem lMG(d a b:ℕ):
  finrank K (space (bd3 d a b))=(d+1)*((a+1)*(b+1)):=by
 simp[dimension,bd3,Fin.prod_univ_succ]
end abk.a5m.cfN
end
end
section
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark abk.Protocol
open scoped Polynomial Classical
variable{u:dNw}{f:a5j}{s:Finset K}
variable{a b d m n B H r:ℕ}
section
abbrev ahI:=MvPolynomial (Fin 5) K
abbrev lI4:=Fin 5 →₀ ℕ
def height(d:ℕ):Fin 5→ℕ:= ![1,0,0,d,d]
def values:Fin 5→ℕ:= ![0,0,0,1,1]
def joint:Fin 5→ℕ:= ![0,1,1,1,1]
def dGM:Fin 3→ℕ:= ![0,1,1]
open Finsupp (weight)
theorem ht(d:ℕ)(i:lI4):weight (height d) i=i 0+d*(i 3+i 4):=by
 simp[Finsupp.weight_eq_sum,Fin.sum_univ_succ,height];ring
theorem lMA(i:lI4):weight values i=i 3+i 4:=by
 simp[Finsupp.weight_eq_sum,Fin.sum_univ_succ,values]
theorem both(i:lI4):weight joint i=i 1+i 2+(i 3+i 4):=by
 simp[Finsupp.weight_eq_sum,Fin.sum_univ_succ,joint,add_assoc]
theorem fy9(i:Fin 3 →₀ ℕ):weight dGM i=i 1+i 2:=by
 simp[Finsupp.weight_eq_sum,Fin.sum_univ_succ,dGM]
def slots(d n B H:ℕ):Set lI4:=
 {i | i 0+d*(i 3+i 4)<n∧i 3+i 4≤B∧i 1+i 2+(i 3+i 4)≤H}
def box(d n B H:ℕ):=restrictSupport K (slots d n B H)
abbrev Pair(a:ℕ):=Σ t:Fin (a+1),Fin (t.val+1)
abbrev atH(d n B H:ℕ):=Σ j:Fin (min B H+1),
  Fin (n-d*j.val)×Fin (j.val+1)×Pair (H-j.val)
theorem lMi{l k:atH d n B H}(h₁:l.1.val=k.1.val)
  (h₂:l.2.1.val=k.2.1.val)(h₃:l.2.2.1.val=k.2.2.1.val)
  (h₄:l.2.2.2.1.val=k.2.2.2.1.val)(h₅:l.2.2.2.2.val=k.2.2.2.2.val):
  l=k:=by
 rcases l with ⟨i,x,y,z,t⟩
 rcases k with ⟨i',x',y',z',t'⟩
 dsimp at *
 have he:i=i':=Fin.ext h₁
 subst i'
 have hf:z=z':=Fin.ext h₄
 subst z'
 rw[Fin.ext h₂,Fin.ext h₃,Fin.ext h₅]
def lKr(i: ↥(slots d n B H)):atH d n B H:=
 have hl:i.val 0+d*(i.val 3+i.val 4)<n:=i.property.1
 have hx:i.val 3+i.val 4≤B:=i.property.2.1
 have hy:i.val 1+i.val 2+(i.val 3+i.val 4)≤H:=i.property.2.2
 ⟨⟨i.val 3+i.val 4,by omega⟩,⟨i.val 0,by dsimp;omega⟩,⟨i.val 3,by dsimp;omega⟩,
  ⟨i.val 1+i.val 2,by dsimp;omega⟩,⟨i.val 1,by dsimp;omega⟩⟩
def read(v:atH d n B H): ↥(slots d n B H):=
 ⟨Finsupp.equivFunOnFinite.symm ![v.2.1.val,v.2.2.2.2.val,v.2.2.2.1.val-v.2.2.2.2.val,
  v.2.2.1.val,v.1.val-v.2.2.1.val],by
  rcases v with ⟨j,x,y,z,t⟩
  have hx:=x.isLt
  have hz:=z.isLt
  have hy:y.val≤j.val:=Nat.le_of_lt_succ y.isLt
  have ht:t.val≤z.val:=Nat.le_of_lt_succ t.isLt
  simp[slots,Nat.add_sub_of_le hy,Nat.add_sub_of_le ht]
  omega⟩
def lKy(d n B H:ℕ): ↥(slots d n B H) ≃ atH d n B H where
 toFun:=lKr
 invFun:=read
 left_inv i:=by
  apply Subtype.ext
  ext j
  fin_cases j<;>simp[read,lKr]
 right_inv v:=by
  rcases v with ⟨j,x,y,z,t⟩
  have hy:y.val≤j.val:=Nat.le_of_lt_succ y.isLt
  have ht:t.val≤z.val:=Nat.le_of_lt_succ t.isLt
  apply lMi<;>simp[lKr,read,Nat.add_sub_of_le hy,Nat.add_sub_of_le ht]
instance kY5:Module.Finite K (box d n B H):=by
 let _:=Fintype.ofEquiv _ (lKy d n B H).symm
 exact Module.Finite.of_basis (basisRestrictSupport K (slots d n B H))
theorem pairs(a:ℕ):Fintype.card (Pair a)=(a+2)*(a+1)/2:=by
 simp only[Pair,Fintype.card_sigma,Fintype.card_fin]
 rw[Fin.sum_univ_eq_sum_range (fun i=>i+1),sum_add_distrib,sum_range_id,
  sum_const,card_range,smul_eq_mul,mul_one]
 rw[show(a+2)*(a+1)=(a+1)*(a+1-1)+2*(a+1) by rw[Nat.add_sub_cancel];ring]
 omega
def volume(d n B H:ℕ):= ∑j∈range (min B H+1),
 (n-d*j)*((j+1)*(((H-j+2)*(H-j+1))/2))
theorem size(d n B H:ℕ):finrank K (box d n B H)=volume d n B H:=by
 let _:=Fintype.ofEquiv _ (lKy d n B H).symm
 unfold box
 rw[finrank_eq_card_basis (basisRestrictSupport K (slots d n B H)),
  Fintype.card_congr (lKy d n B H),Fintype.card_sigma]
 simp only[Fintype.card_prod,Fintype.card_fin,pairs]
 exact Fin.sum_univ_eq_sum_range (fun j=>(n-d*j)*((j+1)*(((H-j+2)*(H-j+1))/2))) _
end
section
def aid:ℕ:=7*176547
def budget(r:ℕ):=189-9*r
def left(r:ℕ):=volume 131071 aid 9 (budget r)
def bg4(r:ℕ):=volume 131071 (aid-(131071+21905)) 8 (budget r-r)
def lwM(r:ℕ):=volume 1 7 6 (budget r)
def lKz(r:ℕ):=volume 1 6 5 (budget r-r)
theorem aas(lo:1≤r)(hi:r≤16):
  262144*lwM r+bg4 r<left r+262144*lKz r:=by
 interval_cases r<;>decide+kernel
end
end abk.a5m.Cut
end
end
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.cfN
open MvPolynomial Finset Module ProximityPrize.Benchmark abk.Protocol
open scoped Polynomial Classical
variable{u:dNw}{f g:a5j}{s:Finset K}
variable{ν:Type} [Fintype ν]{w:ν→ℕ}{a b d t h n:ℕ}
section
abbrev aAM:=finSuccEquiv K 2
def lKC(x:K):dNu →+* dNt:=
 (Polynomial.evalRingHom (C x)).comp aAM.toAlgHom.toRingHom
theorem lKG(x:K)(P:dNu):
  lKC x P=Polynomial.eval (C x) (aAM P):=rfl
theorem lKI(x c:K)(P:dNu):lKC x (c•P)=c•lKC x P:=by
 rw[lKG,lKG,map_smul,Polynomial.eval_smul]
theorem lKH(x:K)(P:dNu)(i:Fin 2):
  degreeOf i (lKC x P)≤degreeOf i.succ P:=by
 rw[lKG,Polynomial.eval_eq_sum_range]
 refine(degreeOf_sum_le ..).trans (Finset.sup_le fun k _=> ?_)
 rw[←map_pow]
 exact(degreeOf_mul_C_le ..).trans (degreeOf_coeff_finSuccEquiv P i k)
def feed(u:dNw)(i:I):dNt:=C (u 0 i)+MvPolynomial.X 0*C (u 1 i)
def feed'(u:dNw)(i:I):dNt:=
 C (a6J.a6M.σ (u 0 i))+MvPolynomial.X 1*C (a6J.a6M.σ (u 1 i))
theorem lJ9(u:dNw)(i:I)(j:Fin 2):
  degreeOf j (feed u i)≤ if j=0 then 1 else 0:=
 (degreeOf_add_le ..).trans (max_le (by simp) ((degreeOf_mul_C_le ..).trans_eq (degreeOf_X ..)))
theorem feed_degree'(u:dNw)(i:I)(j:Fin 2):
  degreeOf j (feed' u i)≤ if j=1 then 1 else 0:=
 (degreeOf_add_le ..).trans (max_le (by simp) ((degreeOf_mul_C_le ..).trans_eq (degreeOf_X ..)))
abbrev Data(d t a b:ℕ):=
 ↥(space (bd3 d a (b+1))) × ↥(space (bd3 t (a+1) b)) × ↥(space (bd3 176546 (a+1) (b+1)))
def site(u:dNw)(i:I):Data d t a b →ₗ[K] dNt where
 toFun r:=lKC (P1.node i) r.1.val*feed u i +
  lKC (P1.node i) r.2.1.val*feed' u i-lKC (P1.node i) r.2.2.val
 map_add' r s:=by simp[add_mul];abel
 map_smul' c r:=by simp[lKI,smul_add,smul_sub]
theorem fits(u:dNw)(i:I)(r:Data d t a b):
  site u i r∈space (bd2 (a+1) (b+1)):=by
 apply(lKo _).mpr
 intro j
 have h₁:=(lKH (P1.node i) r.1.val j).trans ((lKo _).mp r.1.property _)
 have h₂:=(lKH (P1.node i) r.2.1.val j).trans ((lKo _).mp r.2.1.property _)
 have h₃:=(lKH (P1.node i) r.2.2.val j).trans ((lKo _).mp r.2.2.property _)
 refine(degreeOf_sub_le ..).trans (max_le ((degreeOf_add_le ..).trans (max_le
  ((degreeOf_mul_le ..).trans ((Nat.add_le_add h₁ (lJ9 u i j)).trans ?_))
  ((degreeOf_mul_le ..).trans ((Nat.add_le_add h₂ (feed_degree' u i j)).trans ?_)))) (h₃.trans ?_))
 all_goals fin_cases j<;>simp[bd2,bd3]
def hMk(u:dNw):Data d t a b →ₗ[K] (I→ ↥(space (bd2 (a+1) (b+1)))):=
 LinearMap.pi fun i=>(site u i).codRestrict _ (fits u i)
end
section
structure Line(u:dNw) where
 A:dNu
 B:dNu
 R:dNu
 akE:A≠0∨B≠0∨R≠0
 eqns:∀i,lKC (P1.node i) A*feed u i +
  lKC (P1.node i) B*feed' u i=lKC (P1.node i) R
def Bounds(T:Line u)(d t a b:ℕ):=
 (∀j,degreeOf j T.A≤bd3 d a (b+1) j) ∧
 (∀j,degreeOf j T.B≤bd3 t (a+1) b j) ∧
 (∀j,degreeOf j T.R≤bd3 176546 (a+1) (b+1) j)
def fEu(d t a b:ℕ):=
 85597*((a+2)*(b+2))<(d+1)*((a+1)*(b+2))+(t+1)*((a+2)*(b+1))
theorem lJN:
  finrank K (Data d t a b) =
  (d+1)*((a+1)*(b+2))+(t+1)*((a+2)*(b+1))+176547*((a+2)*(b+2)):=by
 rw[finrank_prod,finrank_prod,lMG,lMG,lMG]
 ring
theorem lMb:
  finrank K (I→ ↥(space (bd2 (a+1) (b+1))))=262144*((a+2)*(b+2)):=by
 rw[finrank_pi_fintype]
 simp only[lMF,sum_const,card_univ,smul_eq_mul,Fintype.card_fin]
 rfl
theorem interpolate(u:dNw)(hc:fEu d t a b):∃T:Line u,Bounds T d t a b:=by
 let L:Data d t a b →ₗ[K] (I→ ↥(space (bd2 (a+1) (b+1)))):=hMk u
 have hn:¬ Function.Injective L:=by
  intro he
  have hl:=LinearMap.finrank_le_finrank_of_injective he
  rw[lMb,lJN] at hl
  unfold fEu at hc
  omega
 rw[Function.Injective] at hn
 push Not at hn
 obtain⟨x,y,he,hxy⟩:=hn
 let r:=x-y
 have hv:r≠0:=sub_ne_zero.mpr hxy
 have hz:hMk u r=0:=(map_sub L x y).trans (sub_eq_zero.mpr he)
 have hne:r.1.val≠0∨r.2.1.val≠0∨r.2.2.val≠0:=by
  by_contra! ha
  exact hv (Prod.ext (Subtype.ext ha.1) (Prod.ext (Subtype.ext ha.2.1) (Subtype.ext ha.2.2)))
 refine⟨⟨r.1.val,r.2.1.val,r.2.2.val,hne,?_⟩,(lKo _).mp r.1.property,
  (lKo _).mp r.2.1.property,(lKo _).mp r.2.2.property⟩
 intro i
 have hl:site u i r=0:=congrArg Subtype.val (congrFun hz i)
 exact sub_eq_zero.mp hl
theorem four(u:dNw):
  (∃T:Line u,Bounds T 40121 45475 85600 85600) ∧
  (∃T:Line u,Bounds T 45475 40121 85600 85600) ∧
  (∃T:Line u,Bounds T 45475 45475 7 150) ∧
  (∃T:Line u,Bounds T 45475 45475 150 7):=
 ⟨interpolate u (by unfold fEu;decide+kernel),interpolate u (by unfold fEu;decide+kernel),
  interpolate u (by unfold fEu;decide+kernel),interpolate u (by unfold fEu;decide+kernel)⟩
end
section
open a6J.a6M (p σ)
variable{P Q R:dNu}
section
def encode:dNt →+* Polynomial K:=
 eval₂Hom Polynomial.C ![Polynomial.X,Polynomial.X^p]
def point(z:K):dNt →+* K:=eval ![z,σ z]
theorem dN2(z:K):
  (Polynomial.evalRingHom z).comp encode=point z:=by
 apply MvPolynomial.ringHom_ext
 · intro c;simp[encode,point]
 · intro i
   fin_cases i<;>simp[encode,point,σ,frobenius_def]
def weight(m:Fin 2 →₀ ℕ):=m 0+p*m 1
theorem lJ4(m:Fin 2 →₀ ℕ)(a:K):
  encode (monomial m a)=Polynomial.C a*Polynomial.X^weight m:=by
 unfold encode
 rw[eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp)]
 simp[Fin.prod_univ_succ,weight,pow_add,pow_mul]
theorem lJ3(r:dNt):
  encode r= ∑m∈r.support,Polynomial.C (r.coeff m)*Polynomial.X^weight m:=by
 conv_lhs=>rw[r.as_sum,map_sum]
 exact sum_congr rfl (fun m _=>lJ4 m _)
theorem dNN(r:dNt):
  (encode r).natDegree≤degreeOf 0 r+p*degreeOf 1 r:=by
 rw[lJ3]
 apply Polynomial.natDegree_sum_le_of_forall_le
 intro m hm
 refine(Polynomial.natDegree_C_mul_le ..).trans ?_
 rw[Polynomial.natDegree_X_pow]
 exact Nat.add_le_add (degreeOf_le_iff.mp le_rfl _ hm)
  (Nat.mul_le_mul_left _ (degreeOf_le_iff.mp le_rfl _ hm))
theorem lMH(m n:Fin 2 →₀ ℕ)(hm:m 0<p)(hn:n 0<p)
  (he:weight m=weight n):m=n:=by
 unfold weight p at *
 ext i;fin_cases i
 · change m 0=n 0;omega
 · change m 1=n 1;omega
theorem dNO(r:dNt)(hr:degreeOf 0 r<p)(he:encode r=0):
  r=0:=by
 apply MvPolynomial.ext
 intro m
 change r.coeff m=0
 by_contra hn
 have hm:=MvPolynomial.mem_support_iff.mpr hn
 have hx:=congrArg (fun q:Polynomial K=>q.coeff (weight m)) he
 rw[lJ3] at hx
 simp only[Polynomial.finsetSum_coeff,Polynomial.coeff_zero] at hx
 rw[sum_eq_single_of_mem m hm] at hx
 · simp[Polynomial.coeff_C_mul] at hx;exact hn hx
 intro n hne hnm
 have he':weight m≠weight n:=by
  intro eq
  exact hnm (lMH m n ((degreeOf_le_iff.mp le_rfl _ hm).trans_lt hr)
   ((degreeOf_le_iff.mp le_rfl _ hne).trans_lt hr) eq).symm
 rw[Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,ite_eq_right he',mul_zero]
end
section
open abk.Square
section
def value(z:K):dNu →+* Polynomial K:=
 (Polynomial.mapRingHom (point z)).comp aAM.toAlgHom.toRingHom
def push:dNu →+* Polynomial (Polynomial K):=
 (Polynomial.mapRingHom encode).comp aAM.toAlgHom.toRingHom
theorem bm3(n:ℕ)(P:dNu):
  (push P).coeff n=encode ((aAM P).coeff n):=
 Polynomial.coeff_map encode n
theorem dOi(z:K)(P:dNu):
  value z P=(aAM P).map (point z):=rfl
theorem lLr(z:K)(P:dNu):
  (push P).map (Polynomial.evalRingHom z)=value z P:=by
 change ((aAM P).map encode).map _=_
 rw[Polynomial.map_map,dN2,dOi]
theorem lJ6(x z:K)(P:dNu):
  Polynomial.eval x (value z P)=point z (lKC x P):=by
 have hx:point z (C x)=x:=by simp[point]
 rw[lKG,dOi,←Polynomial.eval_map_apply,hx]
theorem dOj(z:K)(P:dNu):
  (value z P).natDegree≤degreeOf 0 P:=
 Polynomial.natDegree_map_le.trans_eq (natDegree_finSuccEquiv P)
theorem lJ5(h₁:degreeOf 1 P≤a)(h₂:degreeOf 2 P≤b):
  narrow (push P) (a+p*b):=by
 intro i
 rw[bm3]
 exact(dNN _).trans (Nat.add_le_add
  ((degreeOf_coeff_finSuccEquiv P 0 i).trans h₁)
  (Nat.mul_le_mul_left _ ((degreeOf_coeff_finSuccEquiv P 1 i).trans h₂)))
theorem recover(h₁:degreeOf 1 P<p)(he:push P=0):P=0:=by
 apply aAM.injective
 rw[map_zero]
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro n
 rw[Polynomial.coeff_zero]
 apply dNO _ ((degreeOf_coeff_finSuccEquiv P 0 n).trans_lt h₁)
 change encode ((aAM P).coeff n)=0
 rw[←bm3,he,Polynomial.coeff_zero]
def thin(n:ℕ)(P:dNu):=degreeOf 1 P≤n∧degreeOf 2 P≤n
theorem thin.mul(h:thin n P)(l:thin a Q):thin (n+a) (P*Q):=
 ⟨(degreeOf_mul_le ..).trans (Nat.add_le_add h.1 l.1),
  (degreeOf_mul_le ..).trans (Nat.add_le_add h.2 l.2)⟩
theorem thin.sub(h:thin n P)(l:thin n Q):thin n (P-Q):=
 ⟨(degreeOf_sub_le ..).trans (max_le h.1 l.1),
  (degreeOf_sub_le ..).trans (max_le h.2 l.2)⟩
theorem thin.low(h:thin n P):a6J.low s (fun z=>value z P) (n+p*n):=by
 have he:=a6J.lKL (s:=s) (lJ5 h.1 h.2)
 apply a6J.a6M.lH2 he
 exact fun z _=>(lLr z P).symm
theorem thin.only(h:thin n P)(hn:n<p)(hs:n+p*n<s.card)
  (he:∀z∈s,value z P=0):P=0:=
 recover (h.1.trans_lt hn) ((lJ5 h.1 h.2).zero hs
  (fun z hz=>(lLr z P).trans (he z hz)))
end
section
variable{T S W:Line u}
open a6J.a6M (dN5)
section
structure anJ(T:Line u):Prop where
 da:degreeOf 0 T.A≤45475
 db:degreeOf 0 T.B≤45475
 dr:degreeOf 0 T.R≤176546
 sa:thin 85601 T.A
 sb:thin 85601 T.B
 sr:thin 85601 T.R
theorem Bounds.allow(ht:Bounds T d t a b)(hd:d≤45475)(ht':t≤45475)
  (ha:a≤85600)(hb:b≤85600):anJ T:=
 ⟨(ht.1 0).trans hd,(ht.2.1 0).trans ht',ht.2.2 0,
  ⟨(ht.1 1).trans (ha.trans Dp),(ht.1 2).trans (Nat.succ_le_succ hb)⟩,
  ⟨(ht.2.1 1).trans (Nat.succ_le_succ ha),(ht.2.1 2).trans (hb.trans Dp)⟩,
  ⟨(ht.2.2 1).trans (Nat.succ_le_succ ha),(ht.2.2 2).trans (Nat.succ_le_succ hb)⟩⟩
theorem Line.eval_eq(T:Line u)(i:I)(z:K):
  Polynomial.eval (P1.node i) (value z T.A)*(u 0 i+z*u 1 i) +
  Polynomial.eval (P1.node i) (value z T.B)*(u 0 i+z*u 1 i)^p =
  Polynomial.eval (P1.node i) (value z T.R):=by
 have hx:point z (feed u i)=u 0 i+z*u 1 i:=by simp[point,feed]
 have hy:point z (feed' u i)=(u 0 i+z*u 1 i)^p:=by
  change _=σ (u 0 i+z*u 1 i)
  simp[point,feed']
 have he:=congrArg (point z) (T.eqns i)
 rw[map_add,map_mul,map_mul,hx,hy] at he
 rw[lJ6,lJ6,lJ6]
 exact he
theorem anJ.compare(ht:anJ T)(h:Family u f s)(z:K)(hz:z∈s):
  value z T.A*f z+value z T.B*dN5 f z=value z T.R:=by
 by_contra hn
 let r:=value z T.A*f z+value z T.B*dN5 f z-value z T.R
 have he:r≠0:=sub_ne_zero.mpr hn
 have hd:r.natDegree≤176546:=by
  have ha:=(dOj z T.A).trans ht.da
  have hb:=(dOj z T.B).trans ht.db
  have hc:=(dOj z T.R).trans ht.dr
  have hf:=a6J.dN3 h z hz
  have hg:(dN5 f z).natDegree≤131071:=Polynomial.natDegree_map_le.trans hf
  exact(Polynomial.natDegree_sub_le ..).trans (max_le ((Polynomial.natDegree_add_le ..).trans
   (max_le (Polynomial.natDegree_mul_le.trans (Nat.add_le_add ha hf))
    (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hb hg)))) hc)
 have hx:(zeros u f z).card≤r.natDegree:=by
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero he P1.node.injective.injOn
  intro i hi
  have ha:=sub_eq_zero.mp (show Polynomial.eval (P1.node i) (f z)-(u 0 i+z*u 1 i)=0 from
   (mem_filter.mp hi).2)
  unfold r dN5
  rw[Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,
   a6J.a6M.conjugate,ha,sub_eq_zero]
  exact T.eval_eq i z
 exact(by decide:¬176547≤176546) ((h.mass z hz).trans (hx.trans hd))
end
section
theorem collapse(h:dNs u f s)(hn:n≤171202)
  (hp:thin n P)(hq:thin n Q)
  (he:∀z∈s,value z P*f z=value z Q):P=0∧Q=0:=by
 have ht:n<p:=hn.trans_lt Dp
 have hw:n+p*n≤171202+p*171202:=
  Nat.add_le_add hn (Nat.mul_le_mul_left _ hn)
 have hs:n+p*n<s.card:=
  hw.trans_lt (by rw[h.size_eq,lHM];decide+kernel)
 have hx:∀z∈s,value z P=0:=by
  by_contra! hh
  have hc:=a6J.lIk h.toFamily (g:=fun z=>value z P) hh hp.low
   (a6J.a6M.lH2 hq.low he)
  rw[h.size_eq,lHM] at hc
  unfold p at hw
  unfold p at hc
  omega
 refine⟨hp.only ht hs hx,hq.only ht hs (fun z hz=> ?_)⟩
 rw[←he z hz,hx z hz,zero_mul]
theorem anJ.akE(ht:anJ T)(h:dNs u f s):T.B≠0:=by
 intro hb
 have he (z:K) (hz:z∈s):value z T.A*f z=value z T.R:=by
  have hv:=ht.compare h.toFamily z hz
  rwa[hb,map_zero,zero_mul,add_zero] at hv
 obtain⟨ha,hr⟩:=collapse h (by decide:85601≤171202) ht.sa ht.sr he
 exact T.akE.elim (fun hn=>hn ha) (fun hv=>hv.elim (fun hn=>hn hb) (fun hn=>hn hr))
theorem anJ.parallel(ht:anJ T)(hw:anJ W)(h:dNs u f s):
  T.A*W.B=W.A*T.B∧T.R*W.B=W.R*T.B:=by
 have ha:=(ht.sa.mul hw.sb).sub (hw.sa.mul ht.sb)
 have hr:=(ht.sr.mul hw.sb).sub (hw.sr.mul ht.sb)
 suffices he:∀z∈s,
   value z (T.A*W.B-W.A*T.B)*f z=value z (T.R*W.B-W.R*T.B) by
  obtain⟨h₁,h₂⟩:=collapse h (by decide:85601+85601≤171202) ha hr he
  exact⟨sub_eq_zero.mp h₁,sub_eq_zero.mp h₂⟩
 intro z hz
 rw[map_sub,map_sub,map_mul,map_mul,map_mul,map_mul,←ht.compare h.toFamily z hz,
  ←hw.compare h.toFamily z hz]
 ring
end
end
end
end
end abk.a5m.cfN
end
end
end
end GroupLegacyPart123
section GroupLegacyPart124
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.cfN
open MvPolynomial Finset Module ProximityPrize.Benchmark abk.Protocol
open scoped Polynomial Classical
variable{u:dNw}{f g:a5j}{s:Finset K}
variable{ν:Type} [Fintype ν]{w:ν→ℕ}{a b d t h n:ℕ}
open a6J.a6M (p σ)
variable{P Q R:dNu}
open abk.Square
variable{T S W:Line u}
open a6J.a6M (dN5)
section
theorem lJj(hr:IsRelPrime P Q)(x:K):lKC x P≠0∨lKC x Q≠0:=by
 by_contra! hn
 let L:=Polynomial.X-Polynomial.C (C x:dNt)
 have f (R:dNu) (he:lKC x R=0):aAM.symm L∣R:=by
  have h:L∣aAM R:=Polynomial.dvd_iff_isRoot.mpr he
  simpa only[AlgEquiv.symm_apply_apply] using map_dvd aAM.symm h
 have ha:=(hr (f P hn.1) (f Q hn.2)).map aAM
 rw[AlgEquiv.apply_symm_apply] at ha
 exact Polynomial.not_isUnit_X_sub_C _ ha
theorem divide{a b c:dNu}(hr:IsRelPrime P Q)(hp:P≠0)(hc:c≠0)
  (he:a*(c*Q)=b*(c*P)):∃r,a=r*P∧b=r*Q:=by
 rw[←mul_assoc,mul_right_comm,←mul_assoc b,mul_right_comm b] at he
 have hv:=mul_right_cancel₀ hc he
 have hd:P∣a:=hr.dvd_of_dvd_mul_right (show P∣a*Q from ⟨b,by rw[hv,mul_comm]⟩)
 obtain⟨r,rfl⟩:=hd
 refine⟨r,mul_comm ..,mul_right_cancel₀ hp ?_⟩
 rw[←hv];ring
theorem transfer(i:I)(a b r m:dNu)
  (ha:T.A=a*m)(hb:T.B=b*m)(hc:T.R=r*m)(hn:lKC (P1.node i) m≠0):
  lKC (P1.node i) a*feed u i+lKC (P1.node i) b*feed' u i=lKC (P1.node i) r:=by
 have h:=T.eqns i
 rw[ha,hb,hc,map_mul,map_mul,map_mul] at h
 apply mul_right_cancel₀ hn
 rw[add_mul,mul_right_comm _ _ (lKC _ m),mul_right_comm (lKC _ b) _ (lKC _ m)]
 exact h
def k73(T W:Line u):=
 (∀i,degreeOf i T.A≤degreeOf i W.A) ∧
 (∀i,degreeOf i T.B≤degreeOf i W.B) ∧
 (∀i,degreeOf i T.R≤degreeOf i W.R)
theorem dNG{m a b:dNu}(hm:m≠0)(h:b=a*m)(i:Fin 3):
  degreeOf i a≤degreeOf i b:=by
 rw[h]
 by_cases ha:a=0
 · simp[ha]
 rw[degreeOf_mul_eq ha hm];omega
theorem meet(ht:anJ T)(hw:anJ W)(h:dNs u f s):
  ∃U:Line u,k73 U T∧k73 U W:=by
 obtain⟨m,n,b,hr,hb,hb'⟩:=
  UniqueFactorizationMonoid.exists_reduced_factors T.B (ht.akE h) W.B
 have hn:=hw.akE h
 have hm:=ht.akE h
 rw[←hb] at hm
 rw[←hb'] at hn
 have h₁:=right_ne_zero_of_mul hm
 have h₂:=right_ne_zero_of_mul hn
 have h₀:=left_ne_zero_of_mul hm
 obtain⟨ea,ec⟩:=ht.parallel hw h
 rw[←hb,←hb'] at ea ec
 obtain⟨a,ha,ha'⟩:=divide hr h₁ h₀ ea
 obtain⟨r,hc,hc'⟩:=divide hr h₁ h₀ ec
 have ht (i:I):lKC (P1.node i) a*feed u i+lKC (P1.node i) b*feed' u i =
   lKC (P1.node i) r:=by
  rcases lJj hr (P1.node i) with hy|hy
  · exact transfer i a b r m ha hb.symm hc hy
  exact transfer i a b r n ha' hb'.symm hc' hy
 exact⟨⟨a,b,r,.inr (.inl h₀),ht⟩,⟨dNG h₁ ha,dNG h₁ hb.symm,dNG h₁ hc⟩,
  ⟨dNG h₂ ha',dNG h₂ hb'.symm,dNG h₂ hc'⟩⟩
end
section
variable{d' t' a' b':ℕ}
theorem k73.inherit(h:k73 S T)(hb:Bounds T d t a b):
  Bounds S d t a b:=
 ⟨fun i=>(h.1 i).trans (hb.1 i),fun i=>(h.2.1 i).trans (hb.2.1 i),
  fun i=>(h.2.2 i).trans (hb.2.2 i)⟩
theorem Bounds.minimize(ht:Bounds T d t a b)(ht':Bounds T d' t' a' b'):
  Bounds T (min d d') (min t t') (min a a') (min b b'):=by
 refine⟨fun i=> ?_,fun i=> ?_,fun i=> ?_⟩
 · have h₀:=ht.1 i
   have h₁:=ht'.1 i
   fin_cases i<;>simp[bd3] at h₀ h₁ ⊢<;>omega
 · have h₀:=ht.2.1 i
   have h₁:=ht'.2.1 i
   fin_cases i<;>simp[bd3] at h₀ h₁ ⊢<;>omega
 have h₀:=ht.2.2 i
 have h₁:=ht'.2.2 i
 fin_cases i<;>simp[bd3] at h₀ h₁ ⊢<;>omega
theorem gkL(h:dNs u f s)(ht:Bounds T d t a b)(hw:Bounds W d' t' a' b')
  (ht':anJ T)(hw':anJ W):
  ∃U:Line u,Bounds U (min d d') (min t t') (min a a') (min b b'):=by
 obtain⟨U,h₁,h₂⟩:=meet ht' hw' h
 exact⟨U,(h₁.inherit ht).minimize (h₂.inherit hw)⟩
theorem join(h:dNs u f s):∃L:Line u,Bounds L 40121 40121 7 7:=by
 obtain⟨⟨P,hp⟩,⟨Q,hq⟩,⟨R,hr⟩,⟨S,hs⟩⟩:=four u
 obtain⟨U,hu⟩:=gkL h hp hq (hp.allow Dp Dp Dp Dp)
  (hq.allow Dp Dp Dp Dp)
 obtain⟨V,hv⟩:=gkL h hr hs (hr.allow Dp Dp Dp Dp)
  (hs.allow Dp Dp Dp Dp)
 exact gkL h hu hv (hu.allow Dp Dp Dp Dp)
  (hv.allow Dp Dp Dp Dp)
end
section
open a6J.a6M (bjN)
theorem anJ.error(ht:anJ T)(h:Family u f s)(z:K)(hz:z∈s)(i:I):
  Polynomial.eval (P1.node i) (value z T.A)*err u f z i +
  Polynomial.eval (P1.node i) (value z T.B)*(err u f z i)^p=0:=by
 have h₁:=congrArg (Polynomial.eval (P1.node i)) (ht.compare h z hz)
 unfold dN5 at h₁
 rw[Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,a6J.a6M.conjugate] at h₁
 have h₂:=T.eval_eq i z
 have hs (a b:K):(a-b)^p=a^p-b^p:=map_sub σ a b
 unfold err
 rw[hs,mul_sub,mul_sub,sub_add_sub_comm,h₁,h₂,sub_self]
theorem anJ.left(ht:anJ T)(h:dNs u f s)
  (hb:degreeOf 0 T.B≤43690):T.A≠0:=by
 intro he
 let L:=s.filter fun z=>value z T.B≠0
 have aN9 (z:K) (hz:z∈L):(bjN u f z).card≤43690:=by
  obtain⟨hy,hn⟩:=mem_filter.mp hz
  refine le_trans ?_ ((dOj z T.B).trans hb)
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn P1.node.injective.injOn
  intro i hi
  have hv:=ht.error h.toFamily z hy i
  rw[he,map_zero,Polynomial.eval_zero,zero_mul,zero_add] at hv
  exact(mul_eq_zero.mp hv).resolve_right (pow_ne_zero _ (mem_filter.mp hi).2)
 have hl:=a6J.a6M.lHU (h.toFamily.sub (show L⊆s from filter_subset ..)) aN9
 have hm:85601+p*85601<(s \ L).card:=by
  rw[card_sdiff_of_subset (show L⊆s from filter_subset ..),h.size_eq,lHM]
  unfold p
  omega
 apply ht.akE h
 apply ht.sb.only Dp hm
 intro z hz
 exact by_contra fun hn=>(mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,hn⟩)
theorem thin.few(h:thin n P)(hn:n<p)(he:P≠0)(s:Finset K):
  (s.filter fun z=>value z P=0).card≤n+p*n:=
 le_of_not_gt fun hc=>he (h.only hn hc (fun _ hz=>(mem_filter.mp hz).2))
def short(T:Line u):=Bounds T 40121 40121 7 7
theorem short.allowed(h:short T):anJ T:=
 Bounds.allow h Dp Dp Dp Dp
theorem short.akE(ht:short T)(h:dNs u f s):T.A≠0∧T.B≠0:=
 ⟨ht.allowed.left h ((show degreeOf 0 T.B≤40121 from ht.2.1 0).trans Dp),
  ht.allowed.akE h⟩
theorem short.dOg(h:short T):thin 8 T.A:=
 ⟨(show degreeOf 1 T.A≤7 from h.1 1).trans Dp,h.1 2⟩
end
section
def Primitive(P Q R:dNu):=
 ∀F:dNu,F∣P→F∣Q→F∣R→IsUnit F
theorem Primitive.cancel{D M:dNu}(h:Primitive P Q R)(hd:D≠0)
  (hp:D∣M*P)(hq:D∣M*Q)(hr:D∣M*R):D∣M:=by
 obtain⟨a,b,c,hh,h₁,h₂⟩:=UniqueFactorizationMonoid.exists_reduced_factors D hd M
 have hc:c≠0:=left_ne_zero_of_mul (h₁.symm ▸ hd:c*a≠0)
 have hv (T:dNu) (hy:D∣M*T):a∣T:=by
  apply hh.dvd_of_dvd_mul_left
  rw[←h₁,←h₂,mul_assoc] at hy
  exact(mul_dvd_mul_iff_left hc).mp hy
 rw[←h₁,←h₂]
 exact mul_dvd_mul_left _ ((h a (hv P hp) (hv Q hq) (hv R hr)).dvd)
theorem extract(hn:P≠0)(Q R:dNu):
  ∃G A B E:dNu,G≠0∧P=G*A∧Q=G*B∧R=G*E∧Primitive A B E:=by
 obtain⟨a,b,c,hc,ha,hb⟩:=UniqueFactorizationMonoid.exists_reduced_factors P hn Q
 have hcn:c≠0:=left_ne_zero_of_mul (ha.symm ▸ hn:c*a≠0)
 obtain⟨d,e,g,hg,hd,he⟩:=UniqueFactorizationMonoid.exists_reduced_factors c hcn R
 have hgn:g≠0:=left_ne_zero_of_mul (hd.symm ▸ hcn:g*d≠0)
 refine⟨g,d*a,d*b,e,hgn,by rw[←mul_assoc,hd,ha],by rw[←mul_assoc,hd,hb],he.symm,?_⟩
 intro F hf hq hr
 have hrel:IsRelPrime F d:=fun _ hu hv=>hg hv (hu.trans hr)
 exact hc (hrel.dvd_of_dvd_mul_left hf) (hrel.dvd_of_dvd_mul_left hq)
theorem Primitive.site(h:Primitive P Q R)(x:K):
  lKC x P≠0∨lKC x Q≠0∨lKC x R≠0:=by
 by_contra! hn
 let L:=Polynomial.X-Polynomial.C (C x:dNt)
 have f (T:dNu) (he:lKC x T=0):aAM.symm L∣T:=by
  have hw:L∣aAM T:=Polynomial.dvd_iff_isRoot.mpr he
  simpa only[AlgEquiv.symm_apply_apply] using map_dvd aAM.symm hw
 have ha:=(h _ (f P hn.1) (f Q hn.2.1) (f R hn.2.2)).map aAM
 rw[AlgEquiv.apply_symm_apply] at ha
 exact Polynomial.not_isUnit_X_sub_C _ ha
theorem dOd{m a b:dNu}(hm:m≠0)(h:b=m*a)(i:Fin 3):
  degreeOf i a≤degreeOf i b:=dNG hm (h.trans (mul_comm ..)) i
end
section
structure Reduced(P Q R:dNu):Prop where
 prim:Primitive P Q R
 lp:P≠0
 lq:Q≠0
 ca:∀i,degreeOf i P≤bd3 40121 7 8 i
 cb:∀i,degreeOf i Q≤bd3 40121 8 7 i
 cr:∀i,degreeOf i R≤bd3 176546 8 8 i
def defect(u:dNw)(P Q R:dNu)(i:I):dNt:=
 lKC (P1.node i) P*feed u i+lKC (P1.node i) Q*feed' u i-lKC (P1.node i) R
theorem Reduced.site(h:Reduced P Q R)(u:dNw)(i:I)(j:Fin 2):
  degreeOf j (defect u P Q R i)≤8:=by
 let r:Data 40121 40121 7 7:=
  (⟨P,(lKo _).mpr h.ca⟩,⟨Q,(lKo _).mpr h.cb⟩,⟨R,(lKo _).mpr h.cr⟩)
 have ht:=(lKo _).mp (fits u i r) j
 have hx:bd2 (7+1) (7+1) j=8:=by fin_cases j<;>rfl
 exact ht.trans_eq hx
theorem Reduced.cost(h:Reduced P Q R)(u:dNw)(i:I)(s:Finset K):
  (s.filter fun z=>point z (defect u P Q R i)=0∧defect u P Q R i≠0).card≤8+p*8:=by
 let V:=defect u P Q R i
 by_cases hv:V=0
 · simp[show defect u P Q R i=0 from hv]
 have hx:encode V≠0:=fun he=>hv (dNO V ((h.site u i 0).trans_lt Dp) he)
 apply le_trans _ ((dNN V).trans
  (Nat.add_le_add (h.site u i 0) (Nat.mul_le_mul_left p (h.site u i 1))))
 apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hx Function.injective_id.injOn
 intro z hz
 change ((Polynomial.evalRingHom z).comp encode) V=0
 rw[dN2]
 exact(mem_filter.mp hz).2.1
end
section
def lKR(u:dNw)(f:a5j)(s:Finset K)(P Q R:dNu):=
 ∀z∈s, ∀i∈zeros u f z,defect u P Q R i=0
def dNK(f:a5j)(s:Finset K)(P Q R:dNu):=
 ∀z∈s,value z P*f z+value z Q*dN5 f z=value z R
structure aAx(u:dNw) (f:a5j) (s:Finset K) (P Q R:dNu):Prop where
 family:Family u f s
 aaS:133021931750570104≤ s.card
 red:Reduced P Q R
 aAN:lKR u f s P Q R
 law:dNK f s P Q R
theorem dNT{z:K}{i:I}(hi:i∈zeros u f z)
  (he:value z P*f z+value z Q*dN5 f z=value z R):
  point z (defect u P Q R i)=0:=by
 have hx:point z (feed u i)=u 0 i+z*u 1 i:=by simp[point,feed]
 have hy:point z (feed' u i)=(u 0 i+z*u 1 i)^p:=by
  change _=σ (u 0 i+z*u 1 i)
  simp[point,feed']
 have ha:=sub_eq_zero.mp (show Polynomial.eval (P1.node i) (f z)-(u 0 i+z*u 1 i)=0 from
   (mem_filter.mp hi).2)
 have hv:=congrArg (Polynomial.eval (P1.node i)) he
 unfold dN5 at hv
 rw[Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,a6J.a6M.conjugate,ha,
  lJ6,lJ6,lJ6] at hv
 rw[defect,map_sub,map_add,map_mul,map_mul,hx,hy,hv,sub_self]
end
end abk.a5m.cfN
end
end
section
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{u:dNw}{f:a5j}{s:Finset K}
variable{a b d m n B H r:ℕ}
open cfN
variable{P Q R:dNu}{F G L:ahI}{i:I}
def up:dNu →+* ahI:=eval₂Hom C ![MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 2]
def down:ahI →+* dNu:=eval₂Hom C ![MvPolynomial.X 0,MvPolynomial.X 1,MvPolynomial.X 2,0,0]
def row(P Q R:dNu):ahI:=up P*MvPolynomial.X 3+up Q*MvPolynomial.X 4-up R
@[simp] theorem down_up (P:dNu):down (up P)=P:=by
 suffices down.comp up=RingHom.id _ from DFunLike.congr_fun this P
 apply MvPolynomial.ringHom_ext
 · intro c;simp[up,down]
 · intro j;fin_cases j<;>simp[up,down]
theorem lMy(hp:P≠0):up P≠0:=by
 intro h
 exact hp (by rw[←down_up P,h,map_zero])
theorem lMz(P:dNu):abo values 0 (up P):=by
 have h:abo (fun _=>0) 0 P:=by
  intro j _
  simp[Finsupp.weight_eq_sum]
 apply h.substitute
 · intro c;simp only[up,eval₂Hom_C];exact abo.const _
 · intro j;fin_cases j<;>simp[up]<;>exact abo.var _
theorem independent(h:abo values 0 F)(j:Fin 5)(hj:j=3∨j=4):
  pderiv j F=0:=by
 apply pderiv_eq_zero_of_notMem_vars
 intro h'
 obtain⟨e,he,hj'⟩:=an0 h'
 have hx:=h e he
 rw[lMA] at hx
 rcases hj with rfl|rfl<;>omega
theorem lLG(P Q R:dNu):pderiv 3 (row P Q R)=up P:=by
 have he (S:dNu):=independent (lMz S) 3 (.inl rfl)
 simp[row,he,pderiv_X]
theorem lLF(P Q R:dNu):pderiv 4 (row P Q R)=up Q:=by
 have he (S:dNu):=independent (lMz S) 4 (.inr rfl)
 simp[row,he,pderiv_X]
theorem lLA(P Q R:dNu):down (row P Q R)= -R:=by
 rw[row,map_sub,map_add,map_mul,map_mul,down_up,down_up,down_up]
 simp[down]
theorem lLB(hp:P≠0)(Q R:dNu):row P Q R≠0:=by
 intro he
 exact lMy hp (by rw[←lLG P Q R,he,map_zero])
theorem lLE(hp:P≠0)(Q R:dNu):
  weightedTotalDegree values (row P Q R)=1:=by
 have hv:abo values 1 (row P Q R):=
  (((lMz P).mul (abo.var 3)).add
   ((lMz Q).mul (abo.var 4))).sub ((lMz R).mono Dp)
 have h:=lHF.mp hv
 by_contra hn
 have he:=independent (lHF.mpr (show weightedTotalDegree values (row P Q R)≤0
  from by omega)) 3 (.inl rfl)
 rw[lLG] at he
 exact lMy hp he
theorem lKu(hp:P≠0)(Q R:dNu):1≤weightedTotalDegree joint (row P Q R):=by
 rw[←lLE hp Q R]
 exact lHF.mp ((lHF.mpr le_rfl).avs _ (by intro i;fin_cases i<;>decide))
theorem lMx(hp:abo dGM n P):abo joint n (up P):=by
 apply hp.substitute
 · intro c;simp only[up,eval₂Hom_C];exact abo.const _
 · intro j;fin_cases j<;>simp[up]<;>exact abo.var _
theorem lLR(hp:∀i,degreeOf i P≤bd3 d a b i):abo dGM (a+b) P:=by
 intro j hj
 rw[fy9]
 exact Nat.add_le_add (degreeOf_le_iff.mp (hp 1) _ hj) (degreeOf_le_iff.mp (hp 2) _ hj)
theorem lKt(h:Reduced P Q R):weightedTotalDegree joint (row P Q R)≤16:=by
 apply lHF.mp
 exact(((lMx (lLR h.ca)).mul (abo.var 3)).add
  ((lMx (lLR h.cb)).mul (abo.var 4))).sub (lMx (lLR (a:=8) (b:=8) h.cr))
end abk.a5m.Cut
end
end
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.cfN
open MvPolynomial Finset Module ProximityPrize.Benchmark abk.Protocol
open scoped Polynomial Classical
variable{u:dNw}{f g:a5j}{s:Finset K}
variable{ν:Type} [Fintype ν]{w:ν→ℕ}{a b d t h n:ℕ}
open a6J.a6M (p σ)
variable{P Q R:dNu}
open abk.Square
variable{T S W:Line u}
open a6J.a6M (dN5)
theorem Reduced.sa(h:Reduced P Q R):thin 8 P:=
 ⟨(show degreeOf 1 P≤7 from h.ca 1).trans Dp,h.ca 2⟩
theorem Reduced.sb(h:Reduced P Q R):thin 8 Q:=
 ⟨h.cb 1,(show degreeOf 2 Q≤7 from h.cb 2).trans Dp⟩
theorem Reduced.sr(h:Reduced P Q R):thin 8 R:=⟨h.cr 1,h.cr 2⟩
def dOk(P Q:dNu):=max (degreeOf 0 P) (degreeOf 0 Q)
theorem aAx.height(h:aAx u f s P Q R):
  degreeOf 0 R≤131071+dOk P Q:=by
 rw[←natDegree_finSuccEquiv,Polynomial.natDegree_le_iff_coeff_eq_zero]
 intro n hn
 let r:=(aAM R).coeff n
 have ha:degreeOf 0 r≤8:=(degreeOf_coeff_finSuccEquiv R 0 n).trans h.red.sr.1
 have hb:degreeOf 1 r≤8:=(degreeOf_coeff_finSuccEquiv R 1 n).trans h.red.sr.2
 apply dNO r (ha.trans_lt Dp)
 by_contra he
 have hx:s.card≤(encode r).natDegree:=by
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero he Function.injective_id.injOn
  intro z hz
  change ((Polynomial.evalRingHom z).comp encode) r=0
  rw[dN2]
  have hd:=a6J.dN3 h.family z hz
  have hd':(dN5 f z).natDegree≤131071:=Polynomial.natDegree_map_le.trans hd
  have hr:(value z R).natDegree≤131071+dOk P Q:=by
   rw[←h.law z hz,add_comm 131071]
   exact(Polynomial.natDegree_add_le ..).trans (max_le
    (Polynomial.natDegree_mul_le.trans
     (Nat.add_le_add ((dOj z P).trans (le_max_left ..)) hd))
    (Polynomial.natDegree_mul_le.trans
     (Nat.add_le_add ((dOj z Q).trans (le_max_right ..)) hd')))
  have hc:=Polynomial.coeff_eq_zero_of_natDegree_lt (hr.trans_lt hn)
  rw[dOi,Polynomial.coeff_map] at hc
  exact hc
 exact(by decide+kernel:¬133021931750570104≤8+p*8)
  (h.aaS.trans (hx.trans ((dNN r).trans (Nat.add_le_add ha (Nat.mul_le_mul_left _ hb)))))
theorem lKK(h:Family u f s)(hh:133021931750570104≤ s.card)
  (hp:thin 25 P)(hq:thin 25 Q)(he:∀z∈s,value z P*f z=value z Q):
  P=0∧Q=0:=by
 have hs:25+p*25<s.card:=lt_of_lt_of_le (by decide+kernel) hh
 have hx:∀z∈s,value z P=0:=by
  by_contra! hn
  have hc:=a6J.lIk h (g:=fun z=>value z P) hn hp.low
   (a6J.a6M.lH2 hq.low he)
  exact(by decide+kernel:¬133021931750570104≤ max 128399
   (10*max (25+p*25) (25+p*25+1))) (hh.trans hc)
 refine⟨hp.only Dp hs hx,hq.only Dp hs (fun z hz=> ?_)⟩
 rw[←he z hz,hx z hz,zero_mul]
end abk.a5m.cfN
end
end
section
set_option maxHeartbeats 900000
section
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{u:dNw}{f:a5j}{s:Finset K}
variable{a b d m n B H r:ℕ}
open cfN
variable{P Q R:dNu}{F G L:ahI}{i:I}
def lMJ:Fin 3→ℕ:= ![1,0,0]
theorem lKM(hp:abo (height d) n F):degreeOf 0 (down F)≤n:=by
 have hx:abo lMJ n (down F):=by
  apply hp.substitute
  · intro c;simp only[down,eval₂Hom_C];exact abo.const _
  · intro j;fin_cases j<;>simp[down]
    all_goals first | exact abo.zero | exact abo.var _
 apply degreeOf_le_iff.mpr
 intro i hi
 simpa[lMJ,Finsupp.weight_eq_sum,Fin.sum_univ_succ] using hx _ hi
theorem lKP(hp:abo joint n F):abo dGM n (down F):=by
 apply hp.substitute
 · intro c;simp only[down,eval₂Hom_C];exact abo.const _
 · intro j;fin_cases j<;>simp[down]
   all_goals first | exact abo.zero | exact abo.var _
theorem lLz(hp:abo joint n (row P Q R)):
  abo dGM (n-1) P∧abo dGM (n-1) Q∧abo dGM n R:=by
 have ha:=lKP (hp.pd 3)
 have hb:=lKP (hp.pd 4)
 have hc:=(lKP hp).neg
 rw[lLG,down_up] at ha
 rw[lLF,down_up] at hb
 rw[lLA,neg_neg] at hc
 exact⟨ha,hb,hc⟩
theorem lKO(hw:21905≤dOk P Q):
  131071+21905≤weightedTotalDegree (height 131071) (row P Q R):=by
 let h:=weightedTotalDegree (height 131071) (row P Q R)
 have hc:abo (height 131071) h (row P Q R):=lHF.mpr le_rfl
 have ha:=lKM (hc.pd 3)
 have hb:=lKM (hc.pd 4)
 rw[lLG,down_up] at ha
 rw[lLF,down_up] at hb
 have hl:21905≤h-131071:=hw.trans (max_le ha hb)
 change _≤h
 omega
end abk.a5m.Cut
end
end
section
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.lI3
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark abk.Protocol
open scoped Polynomial Classical
variable{u:dNw}{f:a5j}{s:Finset K}{b a j:ℕ}
variable{H B ℓ:ℕ}
abbrev ajz:=JetVariable 1
abbrev At:=ajz→Generic
abbrev Space(A:Type*) [CommRing A]:=MvPolynomial ajz A
abbrev lI2:=Space Generic
abbrev Series:=Space (Polynomial K)
abbrev gen:=MvPolynomial.map (σ:=ajz) toGeneric
def jet(f:a5j)(z:K):ajz→ Polynomial K
 | none=>f z
 | some j=>Polynomial.C (if j=0 then z else z^2130706433)
abbrev j4k(f:a5j) (z:K):=toGeneric ∘ jet f z
theorem lJh(f:a5j):Function.Injective (j4k f):=by
 intro a b he
 apply(toGeneric.comp Polynomial.C).injective
 simpa only[j4k,Function.comp_apply,jet,ite_true,RingHom.comp_apply] using congrFun he (some 0)
def group:ajz→Fin 2
 | none=>0
 | some _=>1
def weights(H B:ℕ):ajz→ℕ
 | none=>B
 | some _=>H
abbrev Seg:=Blocks group
abbrev lI5:=MvPolynomial Seg Generic
structure abn(H B:ℕ):Prop where
 x:0<H
 y:0<B
 sum:H+B<2130706433
theorem abn.pos(h:abn H B)(i:ajz):0<weights H B i:=by
 cases i
 · exact h.y
 · exact h.x
theorem abn.small(h:abn H B)(i:ajz):(weights H B i:Generic)≠0:=by
 intro he
 have hn:=(CharP.cast_eq_zero_iff Generic 2130706433 _).mp he
 apply Nat.not_dvd_of_pos_of_lt (h.pos _) _ hn
 have:=h.sum
 cases i<;>simp only[weights]<;>omega
theorem lJk:Nat.card ajz=3:=by
 rw[Nat.card_eq_fintype_card];simp[ajz,JetVariable]
theorem aav:kYe group 3:=by
 intro n
 let b:Fin 2→ℕ:=fun i=>if i=0 then 1 else 2
 have he:(∏i,(n+Fintype.card (Block group i)).choose (Fintype.card (Block group i))) =
   ∏i,(n+b i).choose (b i):=by
  apply prod_congr rfl
  intro i _
  have h:Fintype.card (Block group i)=b i:=by fin_cases i<;>decide+kernel
  rw[h]
 rw[lJk]
 refine le_trans (le_of_eq ?_) (show(∏i,(n+b i).choose (b i))≤_ from ?_)
 · convert he using 1
   simp only[←Nat.card_eq_fintype_card]
 rw[Fin.prod_univ_succ,Fin.prod_univ_succ]
 norm_num[b]
 have ht:=Nat.add_one_mul_choose_eq (n+2) 2
 rw[show n+3=n+2+1 by omega,mul_comm 3]
 exact(Nat.mul_le_mul_right _ (show n+1≤n+2+1 by omega)).trans_eq ht
def limit(H B:ℕ)(ℓ:ℕ:=389397):ℕ:=(3+max (85598/B) ℓ)*(H*B)
theorem lJO:limit H B=389400*(H*B):=by
 unfold limit
 rw[max_eq_right (show 85598/B≤389397 from (Nat.div_le_self _ _).trans Dp)]
def lLQ(H B ℓ i:ℕ):ℕ:=if i=3 then H*B+2 else limit H B ℓ
theorem abn.aux(h:abn H B):0<H*B∧H≤H*B∧B≤H*B:=by
 exact⟨Nat.mul_pos h.x h.y,Nat.le_mul_of_pos_right H h.y,Nat.le_mul_of_pos_left B h.x⟩
theorem abn.rate(h:abn H B)(i:ℕ):H*B+2≤lLQ H B ℓ i:=by
 have:=h.aux.1
 unfold lLQ limit
 rw[Nat.add_mul]
 split<;>omega
theorem j4x{p:lI2}{a b w e:ℕ}(h:Limits a b w p)
  (hz:B*a≤e)(hy:H*b≤e)(c:At):
  ∃Q:lI5,Q.totalDegree≤e∧seg group Q=pull (weights H B) c p:=by
 refine k0k (fun i=>abo.power ?_ c)
 fin_cases i
 · refine((h.label.scale _).mono hz).avs _ ?_
   rintro (_|j)<;>simp[j4n,group,fee,weights]
 · refine((h.jets.scale _).mono hy).avs _ ?_
   rintro (_|j)<;>simp[j4n,group,fee,weights]
structure aAv(f:a5j) (s:Finset K) (H B L:ℕ) where
 c:At
 T:Finset At
 P:Ideal lI5
 dense:kYc L (T.image (j4G group)) P
 apx:∀x∈T, ∃z∈s,project (weights H B) c x=j4k f z
 scale:abn H B
end abk.a5m.lI3
end
end
end
end
end GroupLegacyPart124
section GroupLegacyPart125
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.lI3
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark abk.Protocol
open scoped Polynomial Classical
variable{u:dNw}{f:a5j}{s:Finset K}{b a j:ℕ}
variable{H B ℓ:ℕ}
section
def charge(H B:ℕ)(ℓ:ℕ:=389397):=3*(3+max (85598/B) ℓ)^2*(H*B^2+2*B)
theorem abn.agx(h:abn H B)(hs:charge H B ℓ<s.card):
  dWr (lLQ H B ℓ) (Nat.card ajz)*3<s.card * ∏i,weights H B i:=by
 have hp:0<B*H*H:=Nat.mul_pos (Nat.mul_pos h.y h.x) h.x
 rw[lJk,Fintype.prod_option]
 norm_num[Fin.prod_univ_succ,weights,dWr,lLQ,limit]
 unfold charge at hs
 convert Nat.mul_lt_mul_of_pos_right hs hp using 1<;>ring
theorem aAv.lKN(V:aAv f s H B (H*B+2)){p:lI2}
  (hne:p≠0)(hp:Limits H B B p)(hz:∀z∈s,eval (j4k f z) p=0):
  dim V.P≤2:=by
 have hb:=V.scale.aux.1
 obtain⟨Q,hQ,heq⟩:=j4x (H:=H) (B:=B) hp (mul_comm _ _).le le_rfl V.c
 have hc:1<((H*B+2:ℕ):ℚ):=by exact_mod_cast (show 1<H*B+2 by omega)
 have hd:(Fintype.card (Fin 2):ℚ)<((H*B+2:ℕ):ℚ):=by
  rw[Fintype.card_fin];exact_mod_cast (show 2<H*B+2 by omega)
 have hm:Q∈V.P:=by
  refine V.dense.avw (by linarith) (by decide:0<1) ?_ ?_
  · intro x hx
    obtain⟨y,hy,rfl⟩:=mem_image.mp (mem_filter.mp hx).1
    obtain⟨z,hz',hproj⟩:=V.apx y hy
    rw[afF,aeval_eq_eval,k0j,heq,kYS,hproj,hz z hz']
  · rw[Nat.cast_one,mul_one]
    exact_mod_cast (hQ.trans_lt (show H*B<H*B+2 by omega))
 have hP:(graph group Generic).IsPrime:=RingHom.ker_isPrime _
 have hn:Q∉graph group Generic:=by
  rw[graph,RingHom.mem_ker,heq]
  exact(map_ne_zero_iff _ (kZW _ V.scale.pos _)).mpr hne
 have hu:=(principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
  hP (f:=Q) hn le_rfl).1
 have hr:dim V.P≤dim (graph group Generic⊔Ideal.span {Q}):=
  natDegree_affineHilbertPolynomial_le_of_le
   (sup_le (V.dense.kZc hc hd) ((Ideal.span_singleton_le_iff_mem _).mpr hm))
 exact(hr.trans hu).trans_eq (congrArg (· - 1) ((dKI _).trans lJk))
abbrev j4g(f:a5j) (s:Finset K) (H B:ℕ) (ℓ:ℕ:=389397):=aAv f s H B (limit H B ℓ)
theorem abn.choose(h:abn H B)(hs:charge H B ℓ<s.card){p:lI2}
  (hne:p≠0)(hp:Limits H B B p)(hz:∀z∈s,eval (j4k f z) p=0):
  Nonempty (j4g f s H B ℓ):=by
 have hcard:=h.agx hs
 rw[←Finset.card_image_of_injective s (lJh f)] at hcard
 obtain⟨c,T,hT,hproj⟩:=kY9 h.pos h.small (s.image (j4k f))
 rw[←hT] at hcard
 let R':=lLQ H B ℓ
 let y:ℕ→ℚ:=fun i=>(dWr R' i:ℚ)
 have hpos (i:ℕ):0<y i:=by
  unfold y
  exact_mod_cast (lGP R' (fun j=>lt_of_lt_of_le (by omega) (h.rate (ℓ:=ℓ) j)) i)
 obtain⟨P,hcl,hu⟩:=aav.choose (T:=T) (p:=y) (by simp[y,dWr]) hpos
  (by unfold y;exact_mod_cast hcard)
 have hv:kYc (R' (dim P)) (T.image (j4G group)) P:=by
  refine⟨y,hpos,?_,hcl⟩
  change (dWr R' (dim P-1):ℚ)*R' (dim P)≤dWr R' (dim P)
  suffices hh:dWr R' (dim P-1)*R' (dim P)=dWr R' (dim P) by
   exact_mod_cast hh.le
  conv=>rhs;rw[←Nat.sub_add_cancel hcl.positive,dWr,Nat.sub_add_cancel hcl.positive]
 have hm:∀x∈T, ∃z∈s,project (weights H B) c x=j4k f z:=by
  intro x hx
  obtain⟨z,hz,hv⟩:=mem_image.mp (hproj x hx)
  exact⟨z,hz,hv.symm⟩
 by_cases hd:dim P=3
 · have hr:R' (dim P)=H*B+2:=by simp[R',lLQ,hd]
   rw[hr] at hv
   let V:aAv f s H B (H*B+2):=⟨c,T,P,hv,hm,h⟩
   have hh:dim P≤2:=V.lKN hne hp hz
   omega
 · have hr:R' (dim P)=limit H B ℓ:=by simp[R',lLQ,hd]
   rw[hr] at hv
   exact⟨⟨c,T,P,hv,hm,h⟩⟩
end
namespace aAv
variable(V:j4g f s H B ℓ)
section
abbrev lLj:=V.T.image (j4G group)
abbrev sample:=agI V.lLj V.P
def aaR:Finset K:=s.filter fun z=>
 ∃x,j4G group x∈V.sample∧project (weights H B) V.c x=j4k f z
theorem sub:V.aaR⊆s:=filter_subset _ _
theorem labelled(y:Seg→Generic)(hy:y∈V.sample):
  ∃z∈V.aaR, ∃x,y=j4G group x∧project (weights H B) V.c x=j4k f z:=by
 obtain⟨x,hx,rfl⟩:=mem_image.mp (mem_filter.mp hy).1
 obtain⟨z,hz,hp⟩:=V.apx x hx
 exact⟨z,mem_filter.mpr ⟨hz,x,hy,hp⟩,x,rfl,hp⟩
theorem above(V:j4g f s H B ℓ):H*B+2≤limit H B ℓ:=by
 have:=V.scale.aux.1
 unfold limit
 rw[Nat.add_mul]
 omega
include V in
theorem aaS:(Fintype.card (Fin 2):ℚ)<limit H B ℓ:=by
 rw[Fintype.card_fin]
 exact_mod_cast (show 2<limit H B ℓ by have:=V.scale.aux.1;have:=V.above;omega)
include V in
theorem one_lt:1<(limit H B ℓ:ℚ):=by
 exact_mod_cast (show 1<limit H B ℓ by have:=V.above;omega)
include V in
theorem j4B:0<(limit H B ℓ:ℚ):=by linarith [V.one_lt]
theorem inhabited:V.aaR.Nonempty:=by
 obtain⟨x,hx⟩:=V.dense.afs V.j4B
 obtain⟨z,hz,_⟩:=V.labelled x hx
 exact⟨z,hz⟩
def floor:Ideal (lI2):=V.P.comap (j4y group)
def aPx:Ideal (lI2):=kYP (weights H B) V.c V.floor
theorem prime:V.aPx.IsPrime:=kZU (V.dense.prime.comap _)
theorem lJV:dim V.aPx=dim V.P:=by
 rw[aPx,kYO _ V.scale.pos]
 let g:lI2 ⧸ V.floor →ₐ[Generic] lI5 ⧸ V.P:=
  Ideal.quotientMapₐ V.P (j4y group) le_rfl
 have hg (p:lI2):g (Ideal.Quotient.mk V.floor p) =
   Ideal.Quotient.mk V.P (j4y group p):=rfl
 apply(natDegree_affineHilbertPolynomial_eq_of_finite_of_injective g _ _).symm
 · apply RingHom.Finite.of_surjective
   intro a
   obtain⟨P,rfl⟩:=Ideal.Quotient.mk_surjective a
   refine⟨Ideal.Quotient.mk V.floor (seg group P),?_⟩
   exact(Ideal.Quotient.eq.mpr (V.dense.j4t V.one_lt V.aaS P)).symm
 · intro a b hab
   obtain⟨u,rfl⟩:=Ideal.Quotient.mk_surjective a
   obtain⟨v,rfl⟩:=Ideal.Quotient.mk_surjective b
   rw[hg,hg,Ideal.Quotient.eq] at hab
   rw[Ideal.Quotient.eq]
   change j4y group (u-v)∈V.P
   rwa[map_sub]
variable{p:lI2}{j₁ j₂ W e:ℕ}
theorem on{z:K}(hp:p∈V.aPx)(hz:z∈V.aaR):
  eval (j4k f z) p=0:=by
 obtain⟨x,hx,he⟩:=(mem_filter.mp hz).2
 have hv:=(mem_filter.mp hx).2 _ (show j4y group (pull (weights H B) V.c p)∈V.P from hp)
 rwa[aeval_eq_eval,k0h,kYS,he] at hv
theorem identity(h:Limits j₁ j₂ W p)
  (hz:B*j₁≤e)(hy:H*j₂≤e)
  (he:e<limit H B ℓ)(hv:∀z∈V.aaR,eval (j4k f z) p=0):p∈V.aPx:=by
 obtain⟨Q,hQ,hq⟩:=j4x h hz hy V.c
 have hm:Q∈V.P:=by
  refine V.dense.avw V.j4B (by decide:0<1) ?_ ?_
  · intro y hy
    obtain⟨z,hz,x,rfl,hx⟩:=V.labelled y hy
    rw[afF,aeval_eq_eval,k0j,hq,kYS,hx,hv z hz]
  · rw[Nat.cast_one,mul_one];exact_mod_cast hQ.trans_lt he
 have hm':=V.dense.j4t V.one_lt V.aaS Q
 rw[hq] at hm'
 change j4y group (pull (weights H B) V.c p)∈V.P
 simpa only[sub_sub_cancel] using V.P.sub_mem hm hm'
end
section
theorem lKW(a:Generic):MvPolynomial.X (some 0)-C a∉V.aPx:=by
 intro he
 obtain⟨z,hz⟩:=V.inhabited
 have hv (x:K) (hx:x∈V.aaR):j4k f x (some 0)=a:=by
  simpa[sub_eq_zero] using V.on he hx
 have hs (x:K) (hx:x∈V.aaR):x=z:=
  (toGeneric.comp Polynomial.C).injective ((hv x hx).trans (hv z hz).symm)
 have linear (i:ajz):MvPolynomial.X i-C (j4k f z i)∈V.aPx:=by
  refine V.identity (j₁:=1) (j₂:=1) (W:=1) (e:=H*B)
   (Limits.sub ?_ (Limits.const _)) (by simpa using V.scale.aux.2.2)
   (by simpa using V.scale.aux.2.1) (by have:=V.above;omega) ?_
  · cases i with
    | none=>exact Limits.kZt.mono le_rfl Dp Dp
    | some i=>exact(Limits.kZr i).mono Dp le_rfl (by omega)
  · intro x hx
    rw[hs x hx];simp
 have hsub:zeroLocus Generic V.aPx⊆{j4k f z}:=by
  intro x hx
  apply Set.mem_singleton_iff.mpr
  funext i
  have ht:=hx _ (linear i)
  simpa[sub_eq_zero] using ht
 have hz0:=(finite_zeroLocus_iff_natDegree_affineHilbertPolynomial_eq_zero _).mp
  ((Set.finite_singleton _).subset hsub)
 exact V.dense.positive.ne' (V.lJV.symm.trans hz0)
def akE(p:lI2):=V.aaR.filter (fun z=>eval (j4k f z) p≠0)
def pin(x:K):lI2:=MvPolynomial.X (some 0)-C (toGeneric (Polynomial.C x))
theorem lLg(T:Finset K):Limits 0 T.card 0 (∏z∈T,pin z):=by
 induction T using Finset.induction_on with
 | empty=>
  rw[prod_empty]
  simpa using (Limits.const (d:=1) (H:=0) (B:=0) (W:=0) (1:Generic))
 | @insert a t ha ih=>
  rw[prod_insert ha,card_insert_of_notMem ha,add_comm t.card]
  exact((Limits.kZr (0:Fin 2)).sub (Limits.const _)).mul ih
theorem many{p:lI2}(h:Limits (2*H) (2*B) j p)(hn:p∉V.aPx):
  85599≤(V.akE p).card:=by
 by_contra! hl
 have hp:=h.mul (lLg (V.akE p))
 have hm:p * ∏z∈V.akE p,pin z∈V.aPx:=by
  refine V.identity hp (e:=H*(2*B+85598)) ?_ ?_ ?_ ?_
  · rw[add_zero]
    nlinarith
  · exact Nat.mul_le_mul_left H (by omega)
  · have h₁:85598<(max (85598/B) ℓ+1)*B:=
     (Nat.div_lt_iff_lt_mul V.scale.y).mp (Nat.lt_succ_of_le (le_max_left ..))
    unfold limit
    convert Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add_left h₁ (2*B)) V.scale.x using 1<;>ring
  intro z hz
  rw[map_mul,map_prod]
  by_cases he:eval (j4k f z) p=0
  · rw[he,zero_mul]
  have hlz:z∈V.akE p:=mem_filter.mpr ⟨hz,he⟩
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hlz (by simp[pin,j4k,jet]))
 have:=V.prime
 obtain⟨x,_,hx⟩:=Ideal.IsPrime.prod_mem_iff.mp ((V.prime.mem_or_mem hm).resolve_left hn)
 exact V.lKW _ hx
end
end aAv
section
theorem j4P(f:a5j)(z:K)(p:Series):
  eval (j4k f z) (gen p)=toGeneric (eval (jet f z) p):=by
 have he:j4k f z=toGeneric ∘ jet f z:=rfl
 rw[he,gen,eval_map,eval₂_comp]
structure Regular(V:j4g f s H B ℓ) (p:Series):Prop where
 zero:gen p∈V.aPx
 cost:Limits H B B p
 diff:gen (pderiv none p)∉V.aPx
def ajR(f:a5j)(s:Finset K)(q:Series):=
 ∀z∈s, ∃n:ℕ,eval (jet f z) ((pderiv none)^[n] q)≠0
theorem aAv.regular(V:j4g f s H B ℓ){q:Series}
  (hq:Limits H B B q)(hz:∀z∈s,eval (jet f z) q=0)
  (hv:ajR f s q):∃p,Regular V p:=by
 have h₀:gen q∈V.aPx:=by
  apply V.identity (hq.auA toGeneric) (e:=H*B) (mul_comm ..).le le_rfl
   (by have:=V.above;omega)
  intro z h
  rw[j4P,hz z (V.sub h),map_zero]
 obtain⟨z,hz'⟩:=V.inhabited
 obtain⟨n,hv'⟩:=hv z (V.sub hz')
 have hn:gen ((pderiv none)^[n] q)∉V.aPx:=by
  intro he
  have hh:=V.on he hz'
  rw[j4P] at hh
  exact hv' ((map_eq_zero_iff _ j4w).mp hh)
 by_contra! hnone
 apply hn
 clear hn hv'
 induction n with
 | zero=>exact h₀
 | succ n ih=>
  have hp (n:ℕ):Limits H B B ((pderiv none)^[n] q):=by
   induction n with
   | zero=>exact hq
   | succ n ih=>
    rw[Function.iterate_succ_apply']
    exact ih.pd none
  rw[Function.iterate_succ_apply']
  exact by_contra fun hn=>hnone _ ⟨ih,hp n,hn⟩
end
section
variable{V:j4g f s H B ℓ}{p:Series}{z:K}
section
theorem lJL(h:Regular V p)(hz:z∈V.aaR):eval (jet f z) p=0:=by
 have hv:=V.on h.zero hz
 rw[j4P] at hv
 exact(map_eq_zero_iff _ j4w).mp hv
variable{g r n:ℕ}
def abb(_:ajz):Series:=0
theorem lL6(j:ajz):
  abo (fee 1 g r 0) (fee 1 g r 0 j) (abb j):=abo.zero
def pivot(p:Series):=(pderiv none p)^2
def lMr(h:abo (fee 1 g r 0) n p):=
 (aeH.kZi none lL6 h).square
theorem ae5(h:Regular V p)(hz:z∈V.aaR)(hw:abo (fee 1 g r 0) n p):
  (lMr hw).Path (jet f z):=by
 apply aeH.kZj none lL6 hw _ (lJL h hz) rfl
 intro j hj
 cases j with
 | none=>contradiction
 | some j=>simp[abb,jet]
theorem lMs(hp:abo (fee 1 g r 0) n p)
  {g' r' n':ℕ}(hq:abo (fee 1 g' r' 0) n' p)(q:Series)(m:ℕ):
  (lMr hp).follow q m=(lMr hq).follow q m:=by
 induction m with
 | zero=>rfl
 | succ m ih=>rw[aeH.follow,aeH.follow,ih];rfl
def lMo(h:Regular V p)(m:ℕ):Series:=
 (lMr h.cost.label).follow (MvPolynomial.X none) m
theorem lMp(h:Regular V p)(m:ℕ):
  Limits (1+m*(2*H)) (m*(2*B)) (m*(2*B)) (lMo h m):=by
 let y:Series:=MvPolynomial.X none
 have hY:Limits 1 0 0 y:=Limits.kZt
 have ht:abo (fee 1 0 1 0) (m*(2*B)) (lMo h m):=by
  rw[lMo,lMs _ h.cost.jets]
  simpa only[zero_add] using (lMr h.cost.jets).kY8 hY.jets m
 refine⟨(lMr h.cost.label).kY8 hY.label m,ht,ht.avs _ ?_⟩
 rintro (_|j)
 · exact le_rfl
 simp[fee];omega
theorem lMq(h:Regular V p)(hz:z∈V.aaR)(m:ℕ):
  eval (jet f z) (lMo h m) =
   eval (jet f z) (pivot p)^m*Polynomial.derivative^[m] (f z):=by
 rw[lMo,aeH.kY7 _ (ae5 h hz h.cost.label),eval_X]
 rfl
end
section
def gate(p:Series):=gen (pivot p)
def factor(p:Series)(f:a5j)(z:K):=
 eval (j4k f z) (gate p)
theorem j4s(h:Regular V p):Limits (2*H) (2*B) (2*B) (gate p):=by
 exact Limits.auA ((h.cost.pd none).pow 2) toGeneric
theorem lKi(h:Regular V p):gate p∉V.aPx:=by
 intro hm
 rw[gate,pivot,map_pow,pow_two] at hm
 exact h.diff ((V.prime.mem_or_mem hm).elim id id)
theorem lHS{m:ℕ}(hm:m<2130706433):(m.factorial:K)≠0:=by
 induction m with
 | zero=>simp
 | succ m ih=>
  rw[Nat.factorial_succ,Nat.cast_mul]
  apply mul_ne_zero _ (ih (by omega))
  intro hz
  exact Nat.not_dvd_of_pos_of_lt (by omega) hm ((CharP.cast_eq_zero_iff K 2130706433 _).mp hz)
abbrev lI6(H B m:ℕ) (q:lI2):=
 Limits (m*(2*H)+1) (m*(2*B)+1) (m*(2*B)+1) q
def reader(h:Regular V p)(m j:ℕ):lI2:=
 C (toGeneric (Polynomial.C (j.factorial:K)⁻¹)) *
  (gate p^(m-j)*gen (lMo h j))
theorem j4F(h:Regular V p){m j:ℕ}(hj:j≤ m):
  lI6 H B m (reader h m j):=by
 have hc:=(lMp h j).auA toGeneric
 refine((((j4s h).pow (m-j)).mul hc).mono ?_ ?_ ?_).alo _
 · rw[add_comm 1,←add_assoc,←Nat.add_mul,Nat.sub_add_cancel hj]
 all_goals rw[←Nat.add_mul,Nat.sub_add_cancel hj];omega
theorem j4E(h:Regular V p){m j:ℕ}(hj:j≤ m)
  (hm:m<2130706433)(hz:z∈V.aaR):
  eval (j4k f z) (reader h m j) =
   factor p f z^m*toGeneric (Polynomial.hasseDeriv j (f z)):=by
 rw[reader,map_mul,eval_C,map_mul,map_pow,j4P,lMq h hz,
  ←kZg (lHS (hj.trans_lt hm)),map_mul,map_mul,map_pow,factor,gate,j4P]
 have he:=Nat.sub_add_cancel hj
 conv_rhs=>lhs;rw[←he,pow_add]
 ring
end
section
abbrev baseK:K →+* Generic:=toGeneric.comp Polynomial.C
abbrev aEe(J:Finset I):=131072-J.card
theorem lLU(J:Finset I)(t:I):
  ∃(α:Fin (aEe J)→Generic) (β: ↥J→Generic),
   ∀q:Polynomial K,q.natDegree≤131071 →
    baseK (q.eval (P1.node t)) =
     (∑j,α j*toGeneric (Polynomial.hasseDeriv j.val q)) +
      ∑j,β j*baseK (q.eval (P1.node j.val)):=by
 let x: ↥J→Generic:=fun j=>baseK (P1.node j.val)
 have hi:Function.Injective x:=fun i j he=>
  Subtype.ext (P1.node.injective (baseK.injective he))
 have hd (j: ↥J):x j≠toGeneric Polynomial.X:=fun he=>
  Polynomial.X_ne_C (P1.node j.val) (j4w he.symm)
 have hm:131071<aEe J+Fintype.card ↥J:=by
  rw[Fintype.card_coe];unfold aEe;omega
 obtain⟨α,β,he⟩:=kZJ hi hd hm (baseK (P1.node t))
 refine⟨α,β,fun q hq=> ?_⟩
 have h:=he (q.map baseK) (Polynomial.natDegree_map_le.trans hq)
 simp only[x,Polynomial.eval_map_apply,Polynomial.hasseDeriv_map] at h
 simp only[baseK,kYz] at h
 exact h
def target(u:dNw)(p:Series)(m:ℕ)(t:I):lI2:=
 gate p^m*(C (baseK (u 0 t))+C (baseK (u 1 t))*MvPolynomial.X (some 0))
theorem lMa(h:Regular V p)(m:ℕ)(u:dNw)(t:I):
  lI6 H B m (target u p m t):=by
 have h₀:Limits 0 1 0 (C (baseK (u 0 t)) +
   C (baseK (u 1 t))*MvPolynomial.X (some 0):lI2):=
  (Limits.const _).add ((Limits.kZr (0:Fin 2)).alo _)
 exact(((j4s h).pow m).mul h₀).mono (by omega) le_rfl (by omega)
theorem lL9(p:Series)(m:ℕ)(u:dNw)(t:I)
  (z:K)(f:a5j):
  eval (j4k f z) (target u p m t) =
   factor p f z^m*baseK (u 0 t+z*u 1 t):=by
 rw[target,map_mul,map_pow,map_add,eval_C,map_mul,eval_X,eval_C,map_add,map_mul]
 change _*(_+_*baseK z)=_
 rw[mul_comm (baseK (u 1 t))]
 rfl
def lLS(V:j4g f s H B ℓ)(p:Series)(u:dNw):=
 common u f (V.akE (gate p))
theorem lLT(h:Regular V p)(hu:Family u f s):
  (lLS V p u).card<131072:=by
 have ha:V.akE (gate p)⊆s:=(filter_subset _ _).trans V.sub
 have ht:=V.many (j4s h) (lKi h)
 exact lt_of_not_ge fun hc=>(by
  have hh:=lHH (hu.sub ha) hc
  omega)
theorem lKv(h:Regular V p)(hu:Family u f s)
  (t: ↥(lLS V p u))(hz:z∈V.aaR):
  eval (j4k f z) (target u p (aEe (lLS V p u)) t.val) =
   factor p f z^aEe (lLS V p u)*baseK ((f z).eval (P1.node t.val)):=by
 rw[lL9]
 by_cases hf:factor p f z=0
 · have ht:=lLT h hu
   have hn:aEe (lLS V p u)≠0:=by unfold aEe;omega
   rw[hf,zero_pow hn,zero_mul,zero_mul]
 have hz':z∈V.akE (gate p):=mem_filter.mpr ⟨hz,hf⟩
 have ht:err u f z t.val=0:=(mem_filter.mp t.property).2 z hz'
 rw[sub_eq_zero.mp ht]
end
section
theorem lLt(h:Regular V p)(hu:Family u f s)(t:I):
  ∃q:lI2,lI6 H B (aEe (lLS V p u)) q ∧
   ∀z∈V.aaR,eval (j4k f z) q =
    factor p f z^aEe (lLS V p u)*baseK (err u f z t):=by
 let J:=lLS V p u
 let m:=aEe J
 have hm:m<2130706433:=by unfold m aEe;omega
 obtain⟨α,β,he⟩:=lLU J t
 let g:= ∑j:Fin m,C (α j)*reader h m j.val
 let r:= ∑j: ↥J,C (β j)*target u p m j.val
 have hg:lI6 H B m g:=Limits.sum fun j _=>
  (j4F h j.isLt.le).alo _
 have hr:lI6 H B m r:=Limits.sum fun j _=>
  (lMa h m u j.val).alo _
 refine⟨g+r-target u p m t,(hg.add hr).sub (lMa h m u t),?_⟩
 intro z hz
 have hp:(f z).natDegree≤131071:=by
  by_cases hq:f z=0
  · simp[hq]
  exact Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt hq).mpr (hu.deg z (V.sub hz)))
 rw[map_sub,map_add,lL9,err,map_sub,mul_sub]
 refine congrArg (· - factor p f z^m*baseK (u 0 t+z*u 1 t)) ?_
 rw[he _ hp,mul_add,Finset.mul_sum,Finset.mul_sum]
 unfold g r
 rw[map_sum,map_sum]
 refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (Finset.sum_congr rfl ?_)
 · intro j _
   rw[map_mul,eval_C,j4E h j.isLt.le hm hz]
   exact mul_left_comm _ _ _
 · intro j _
   rw[map_mul,eval_C,lKv h hu j hz]
   exact mul_left_comm _ _ _
def ajs(H B m:ℕ):=(2*m+1)*(H*B)
theorem lLq(h:Regular V p)(hu:Family u f s)(t:I)
  (ht:t∉lLS V p u):
  ∃Q:lI5,Q.totalDegree≤ajs H B (aEe (lLS V p u))∧Q∉V.P ∧
   ∀z∈V.aaR, ∀x:At,project (weights H B) V.c x=j4k f z →
    t∈zeros u f z→eval (j4G group x) Q=0:=by
 obtain⟨q,hq,hv⟩:=lLt h hu t
 obtain⟨Q,hQ,hq'⟩:=j4x (H:=H) (B:=B) (e:=ajs H B (aEe (lLS V p u))) hq
  (by unfold ajs;nlinarith only[V.scale.aux.2.2])
  (by unfold ajs;nlinarith only[V.scale.aux.2.1]) V.c
 refine⟨Q,hQ,?_,?_⟩
 · intro hP
   apply ht
   refine mem_filter.mpr ⟨mem_univ _,fun z hz=> ?_⟩
   obtain⟨hz',hn⟩:=mem_filter.mp hz
   obtain⟨x,hx,he⟩:=(mem_filter.mp hz').2
   have hm:=(mem_filter.mp hx).2 Q hP
   rw[aeval_eq_eval,k0j,hq',kYS,he,hv z hz'] at hm
   exact(map_eq_zero_iff baseK baseK.injective).mp
    ((mul_eq_zero.mp hm).resolve_left (pow_ne_zero _ hn))
 · intro z hz x hx hi
   rw[k0j,hq',kYS,hx,hv z hz,(mem_filter.mp hi).2,map_zero,mul_zero]
end
end
end abk.a5m.lI3
end
end
end GroupLegacyPart125
section GroupLegacyPart126
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
section
set_option maxHeartbeats 900000
section
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.lI3
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark abk.Protocol
open scoped Polynomial Classical
variable{u:dNw}{f:a5j}{s:Finset K}{b a j:ℕ}
variable{H B:ℕ}
section
variable{V:j4g f s H B}{p:Series}{z:K}
theorem lKq(h:abn H B)(c:ℕ)(hc:c<131072):
  (262144-c)*ajs H B (131072-c)<limit H B*(A-c):=by
 have hh:(262144-c)*(2*(131072-c)+1)<389400*(A-c):=by
  unfold A
  have h₁:c≤262144:=by omega
  have h₂:c≤176547:=by omega
  zify [h₁,h₂,hc.le]
  nlinarith [mul_nonneg (Int.natCast_nonneg c)
   (show 0≤131072-(c:ℤ) by omega)]
 rw[lJO]
 unfold ajs
 rw[←mul_assoc,mul_right_comm 389400]
 exact Nat.mul_lt_mul_of_pos_right hh h.aux.1
theorem agx(h:abn H B){J:Finset I}(hc:J.card<131072){Q:I→lI5}
  (hq:∀t∉J,(Q t).totalDegree≤ajs H B (aEe J)):
  (∏t∈univ \ J,Q t).totalDegree<limit H B*(A-J.card):=by
 refine(totalDegree_finsetProd _ _).trans_lt ?_
 refine(sum_le_sum fun t ht=>hq t (mem_sdiff.mp ht).2).trans_lt ?_
 rw[sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ _),card_univ,IRSProfile.card_index]
 exact lKq h _ hc
theorem adO{d:ℕ}{J:Finset I}{Q:I→lI5}{x:Seg→Generic}
  (hz:d≤(zeros u f z).card)
  (hv:∀t∉J,t∈zeros u f z→eval x (Q t)=0):
  ∏t∈univ \ J,Q t∈afE x (d-J.card):=by
 let H:=zeros u f z \ J
 have hs:H⊆univ \ J:=sdiff_subset_sdiff (subset_univ _) le_rfl
 have ha:d-J.card≤H.card:=
  (Nat.sub_le_sub_right hz _).trans (le_card_sdiff ..)
 have hi: ∏t∈H,Q t∈ ∏_t∈H,afE x 1:=by
  apply Ideal.prod_mem_prod
  intro t ht
  rw[afF,aeval_eq_eval]
  exact hv t (mem_sdiff.mp ht).2 (mem_sdiff.mp ht).1
 rw[prod_const] at hi
 rw[anC,←prod_sdiff hs]
 exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right ha hi)
theorem lK6(V:j4g f s H B){d:ℕ}{J:Finset I}{Q:I→lI5}
  (hm:∀z∈s,d≤(zeros u f z).card)
  (hv:∀t∉J, ∀z∈V.aaR, ∀x:At,project (weights H B) V.c x=j4k f z →
    t∈zeros u f z→eval (j4G group x) (Q t)=0):
  ∀y∈V.sample, ∏t∈univ \ J,Q t∈afE y (d-J.card):=by
 intro y hy
 obtain⟨z,hz,x,rfl,he⟩:=V.labelled y hy
 exact adO (hm z (V.sub hz)) (fun t ht=>hv t ht z hz x he)
theorem ab6(V:j4g f s H B){d:ℕ}{J:Finset I}{Q:I→lI5}
  (hm:∀z∈s,d≤(zeros u f z).card)
  (ht:0<d-J.card)
  (hc:(∏t∈univ \ J,Q t).totalDegree<limit H B*(d-J.card))
  (hn:∀t∉J,Q t∉V.P)
  (hv:∀t∉J, ∀z∈V.aaR, ∀x:At,project (weights H B) V.c x=j4k f z →
    t∈zeros u f z→eval (j4G group x) (Q t)=0):False:=by
 have hsites:=lK6 (u:=u) (d:=d) (J:=J) (Q:=Q) V hm hv
 have he: ∏t∈univ \ J,Q t∈V.P:=
  V.dense.avw V.j4B ht hsites (by exact_mod_cast hc)
 have:=V.dense.prime
 obtain⟨t,ht,hh⟩:=Ideal.IsPrime.prod_mem_iff.mp he
 exact hn t (mem_sdiff.mp ht).2 hh
theorem j4q(h:Regular V p)(hu:Family u f s):False:=by
 let J:=lLS V p u
 have hc:J.card<131072:=lLT h hu
 choose! Q hq hn hv using lLq h hu
 have ht:0<A-J.card:=by unfold A;omega
 exact ab6 V hu.mass ht (agx V.scale hc hq) hn hv
theorem count(h:abn H B)(hu:Family u f s){q:Series}
  (hn:q≠0)(hp:Limits H B B q)(hz:∀z∈s,eval (jet f z) q=0)
  (hv:ajR f s q):s.card≤charge H B:=by
 by_contra! hs
 have hne:gen q≠0:=(map_ne_zero_iff _ (MvPolynomial.map_injective _ j4w)).mpr hn
 have he (z:K) (hh:z∈s):eval (j4k f z) (gen q)=0:=by
  rw[j4P,hz z hh,map_zero]
 obtain⟨V⟩:=h.choose hs hne (hp.auA toGeneric) he
 obtain⟨p,hh⟩:=V.regular hp hz hv
 exact j4q hh hu
end
section
theorem lJH {q : Series} {d : ℕ}
    (hn : gen q ≠ 0) (hd : (gen q).totalDegree ≤ d) (hb : d < 2130706433) :
    ∃ n : ℕ, let r := gen ((pderiv none)^[n] q)
             r ≠ 0 ∧ r.totalDegree ≤ d ∧ none ∉ r.vars := by
  induction d generalizing q with
  | _ =>
    by_cases hi : none ∈ (gen q).vars
    · have he := aoT (hd.trans_lt hb) hi
      have hh := aBF _ he
      rw [pderiv_map] at he hh
      first
      | omega
      | rename_i d ih
        obtain ⟨n,h₁,h₂,h₃⟩ := ih (q := pderiv none q) he (by unfold gen at *;omega) (by omega)
        refine ⟨n+1,?_⟩
        rw [Function.iterate_succ_apply]
        exact ⟨h₁,h₂.trans (Nat.le_succ _),h₃⟩
    · exact ⟨0,hn,hd,hi⟩
def compress:lI2 →+* Polynomial Generic:=
 eval₂Hom Polynomial.C (fun i:ajz=>
  i.elim 1 (fun j=>if j=0 then Polynomial.X else Polynomial.X^2130706433))
def index(m:ajz →₀ ℕ):ℕ:=m (some 0)+2130706433*m (some 1)
theorem lJE(m:ajz →₀ ℕ)(a:Generic):
  compress (monomial m a)=Polynomial.C a*Polynomial.X^index m:=by
 unfold compress
 rw[eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp)]
 simp[ajz,JetVariable,Fintype.prod_option,Fin.prod_univ_succ,index,pow_add,pow_mul]
theorem lJD(r:lI2):
  compress r= ∑m∈r.support,Polynomial.C (r.coeff m)*Polynomial.X^index m:=by
 conv_lhs=>rw[r.as_sum,map_sum]
 exact sum_congr rfl (fun m _=>lJE m _)
variable{r:lI2}
theorem lJB(r:lI2):
  (compress r).natDegree≤r.totalDegree*2130706434:=by
 rw[lJD]
 apply Polynomial.natDegree_sum_le_of_forall_le
 intro m hm
 refine(Polynomial.natDegree_C_mul_le ..).trans ?_
 rw[Polynomial.natDegree_X_pow]
 have hd (i:ajz):m i≤r.totalDegree:=
  (le_degreeOf_of_mem_support _ hm).trans (degreeOf_le_totalDegree _ _)
 unfold index
 have:=hd (some 0)
 have:=hd (some 1)
 omega
theorem absent{m:ajz →₀ ℕ}(hr:none∉r.vars)(hm:m∈r.support):m none=0:=by
 have he:degreeOf none r=0:=by
  by_contra hn
  exact hr (mem_vars_iff_degreeOf_ne_zero.mpr hn)
 exact Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support _ hm).trans_eq he)
theorem dUH(hr:none∉r.vars)(hd:r.totalDegree<2130706433)
  {m n:ajz →₀ ℕ}(hm:m∈r.support)(hn:n∈r.support)
  (he:index m=index n):m=n:=by
 have ha:=(le_degreeOf_of_mem_support (some 0) hm).trans_lt
  ((degreeOf_le_totalDegree _ _).trans_lt hd)
 have hb:=(le_degreeOf_of_mem_support (some 0) hn).trans_lt
  ((degreeOf_le_totalDegree _ _).trans_lt hd)
 unfold index at he
 ext i
 cases i with
 | none=>rw[absent hr hm,absent hr hn]
 | some i=>
  fin_cases i
  · change m (some 0)=n (some 0);omega
  · change m (some 1)=n (some 1);omega
theorem lJC(hr:none∉r.vars)(hd:r.totalDegree<2130706433)
  (hn:r≠0):compress r≠0:=by
 intro he
 obtain⟨m,hm⟩:=support_nonempty.mpr hn
 have hx:=congrArg (fun q:Polynomial Generic=>q.coeff (index m)) he
 rw[lJD] at hx
 simp only[Polynomial.finsetSum_coeff,Polynomial.coeff_zero] at hx
 rw[sum_eq_single_of_mem m hm] at hx
 · simp[Polynomial.coeff_C_mul] at hx;exact mem_support_iff.mp hm hx
 intro n hne hnm
 have he':index m≠index n:=fun h=>hnm (dUH hr hd hm hne h).symm
 rw[Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,ite_eq_right he',mul_zero]
theorem lJA(hr:none∉r.vars)(f:a5j)(z:K):
  Polynomial.eval (baseK z) (compress r)=eval (j4k f z) r:=by
 rw[lJD,Polynomial.eval_finsetSum]
 conv_rhs=>rw[r.as_sum,map_sum]
 apply sum_congr rfl
 intro m hm
 rw[eval_monomial,Finsupp.prod_fintype _ _ (by simp)]
 have hx:=absent hr hm
 simp[ajz,JetVariable,Fintype.prod_option,Fin.prod_univ_succ,index,pow_add,pow_mul,
  j4k,baseK,jet,hx]
end
section
theorem bound(h:abn H B)(hu:Family u f s){q:Series}
  (hn:q≠0)(hp:Limits H B B q)(hz:∀z∈s,eval (jet f z) q=0):
  s.card≤charge H B+(H+B)*2130706434:=by
 have he:gen q≠0:=(map_ne_zero_iff _ (MvPolynomial.map_injective _ j4w)).mpr hn
 obtain⟨n,hr,hd,ha⟩:=lJH he (hp.auA toGeneric).total h.sum
 let r:=gen ((pderiv none)^[n] q)
 let t:=s.filter fun z=>eval (j4k f z) r=0
 have ht:t.card≤(H+B)*2130706434:=by
  refine le_trans ?_ ((lJB r).trans (Nat.mul_le_mul_right _ hd))
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
   (lJC ha (hd.trans_lt h.sum) hr) baseK.injective.injOn
  intro z hz'
  rw[lJA ha f]
  exact(mem_filter.mp hz').2
 have vis:ajR f (s \ t) q:=by
  intro z hs
  refine⟨n,fun h₁=>(mem_sdiff.mp hs).2 (mem_filter.mpr ⟨(mem_sdiff.mp hs).1,?_⟩)⟩
  unfold r
  rw[j4P,h₁,map_zero]
 have hsub:s \ t⊆s:=sdiff_subset
 have hv:=count h (hu.sub hsub) hn hp (fun z ht'=>hz z (hsub ht')) vis
 have hl:=le_card_sdiff t s
 omega
theorem stop(hu:Family u f s)(hs:133021931750570104≤ s.card){q:Series}
  (hn:q≠0)(hp:Limits 9 180 180 q)(hz:∀z∈s,eval (jet f z) q=0):
  False:=by
 have hl:=bound ⟨by decide,by decide,by decide⟩ hu hn hp hz
 exact(not_lt_of_ge (hs.trans hl)) (by decide+kernel)
end
end abk.a5m.lI3
end
end
section
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{u:dNw}{f:a5j}{s:Finset K}
variable{a b d m n B H r:ℕ}
open cfN
variable{P Q R:dNu}{F G L:ahI}{i:I}
open lI3 (Series ajz jet)
open a6J.a6M (p σ dN5)
variable{z:K}{e:lI4}
abbrev Source(r:ℕ):=box 131071 aid 9 (budget r)
abbrev lI0(r:ℕ):=box 131071 (aid-(131071+21905)) 8 (budget r-r)
abbrev lI8(r:ℕ):=box 1 6 5 (budget r-r)
theorem aF8(hn:0<n):
  F∈box d n B H↔abo (height d) (n-1) F∧abo values B F ∧
   abo joint H F:=by
 rw[box,mem_restrictSupport_iff]
 constructor
 · intro hs
   refine⟨fun i hi=> ?_,fun i hi=> ?_,fun i hi=> ?_⟩
   · rw[ht];exact Nat.le_sub_one_of_lt (hs hi).1
   · rw[lMA];exact(hs hi).2.1
   · rw[both];exact(hs hi).2.2
 · rintro ⟨ha,hb,hc⟩ e he
   refine⟨?_,?_,?_⟩
   · rw[←ht];exact(ha e he).trans_lt (by omega)
   · rw[←lMA];exact hb e he
   · rw[←both];exact hc e he
theorem divide(h:Reduced P Q R)(hl:21905≤dOk P Q)
  (hr:weightedTotalDegree joint (row P Q R)=r)
  (hf:F∈Source r)(he:F=row P Q R*G):G∈lI0 r:=by
 by_cases hg:G=0
 · rw[hg];exact Submodule.zero_mem _
 have hn:=lLB h.lp Q R
 obtain⟨ha,hb,hc⟩:=(aF8 (by decide:0<aid)).mp hf
 have h₁:=lHF.mp ha
 have h₂:=lHF.mp hb
 have h₃:=lHF.mp hc
 rw[he,lHG hn hg] at h₁ h₂ h₃
 rw[lLE h.lp] at h₂
 rw[hr] at h₃
 have hm:=lKO (R:=R) hl
 apply(aF8 (by decide:0<aid-(131071+21905))).mpr
 exact⟨lHF.mpr (by omega),lHF.mpr (by omega),lHF.mpr (by omega)⟩
def multiples(L:ahI)(r:ℕ): ↥(lI0 r) →ₗ[K] ahI where
 toFun x:=L*x.val
 map_add' x y:=mul_add _ _ _
 map_smul' c x:=mul_smul_comm _ _ _
theorem select{M N:Type} [AddCommGroup M][Module K M][Module.Finite K M]
  [AddCommGroup N][Module K N][Module.Finite K N]
  (g:M →ₗ[K] N)(t:M →ₗ[K] ahI)
  (hi:∀x∈LinearMap.ker g,t x=0→x=0)
  (hl:finrank K N+finrank K (lI0 r)<finrank K M)(L:ahI):
  ∃x∈LinearMap.ker g,t x∉LinearMap.range (multiples L r):=by
 by_contra! hn
 let φ:=t.comp (LinearMap.ker g).subtype
 have hh:Function.Injective φ:=by
  intro a b he
  exact Subtype.ext (sub_eq_zero.mp (hi (a.val-b.val)
   (Submodule.sub_mem _ a.property b.property) ((map_sub ..).trans (sub_eq_zero.mpr he))))
 have hx:LinearMap.range φ≤LinearMap.range (multiples L r):=by
  rintro _ ⟨x,rfl⟩
  exact hn _ x.property
 have hker:=(LinearMap.finrank_range_of_inj hh).symm.le.trans
  ((Submodule.finrank_mono hx).trans (LinearMap.finrank_range_le _))
 have hdim:=g.finrank_range_add_finrank_ker
 have hi':=(LinearMap.range g).finrank_le
 omega
end abk.a5m.Cut
end
end
end
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.cfN
open MvPolynomial Finset Module ProximityPrize.Benchmark abk.Protocol
open scoped Polynomial Classical
variable{u:dNw}{f g:a5j}{s:Finset K}
variable{ν:Type} [Fintype ν]{w:ν→ℕ}{a b d t h n:ℕ}
open a6J.a6M (p σ)
variable{P Q R:dNu}
open abk.Square
variable{T S W:Line u}
open a6J.a6M (dN5)
section
def pin(i:ν)(x:K):MvPolynomial ν K →+* MvPolynomial ν K:=
 eval₂Hom C (fun j=>if i=j then C x else MvPolynomial.X j)
omit [Fintype ν] in
@[simp] theorem lLa (i:ν) (x c:K):pin i x (C c)=C c:=eval₂Hom_C ..
omit [Fintype ν] in
@[simp] theorem lLb (i j:ν) (x:K):
  pin i x (MvPolynomial.X j)=if i=j then C x else MvPolynomial.X j:=
 eval₂Hom_X' ..
theorem lLc(i:ν)(x:K)(g:MvPolynomial ν K)(j:ν):
  degreeOf j (pin i x g)≤ if i=j then 0 else degreeOf j g:=by
 conv_lhs=>rw[g.as_sum,map_sum]
 refine(degreeOf_sum_le ..).trans (Finset.sup_le fun m hm=> ?_)
 rw[pin,eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp)]
 refine(degreeOf_C_mul_le ..).trans ((degreeOf_prod_le ..).trans ?_)
 rw[sum_eq_single j]
 · refine(degreeOf_pow_le ..).trans ?_
   by_cases hj:i=j
   · simp[hj]
   simpa[hj,degreeOf_X] using (degreeOf_le_iff.mp le_rfl m hm:m j≤degreeOf j g)
 · intro k _ hne
   apply Nat.eq_zero_of_le_zero
   refine(degreeOf_pow_le ..).trans ?_
   split<;>simp[degreeOf_X,hne.symm]
 · simp
theorem lLf(i:ν)(x:K)(g:MvPolynomial ν K)(j:ν):
  degreeOf j (pin i x g)≤degreeOf j g:=
 (lLc ..).trans (by split<;>omega)
theorem lLd(i:ν)(x:K)(g:MvPolynomial ν K):
  degreeOf i (pin i x g)=0:=
 Nat.eq_zero_of_le_zero ((lLc ..).trans (by simp))
@[simp] theorem lKD (x c:K):lKC x (C c)=C c:=by
 rw[lKG,aAM,finSuccEquiv_apply,eval₂Hom_C,RingHom.comp_apply,Polynomial.eval_C]
@[simp] theorem lKE (x:K) (j:Fin 2):
  lKC x (MvPolynomial.X j.succ)=MvPolynomial.X j:=by
 rw[lKG,aAM,finSuccEquiv_X_succ,Polynomial.eval_C]
@[simp] theorem lKF (x:K):lKC x (MvPolynomial.X 0)=C x:=by
 rw[lKG,aAM,finSuccEquiv_X_zero,Polynomial.eval_X]
theorem commute(j:Fin 2)(x z:K)(P:dNu):
  lKC x (pin j.succ z P)=pin j z (lKC x P):=by
 suffices hh:(lKC x).comp (pin j.succ z)=(pin j z).comp (lKC x) by
  exact DFunLike.congr_fun hh P
 apply MvPolynomial.ringHom_ext
 · intro c;simp
 intro i
 refine Fin.cases ?_ (fun i=> ?_) i
 · simp
 simp only[RingHom.comp_apply,lLb,lKE,Fin.succ_inj]
 by_cases h:j=i<;>simp[h]
end
section
def coord(i:Fin 2)(z:K):= ![z,σ z] i
theorem lJI(i:Fin 2):Function.Injective (coord i):=by
 fin_cases i
 · exact Function.injective_id
 exact σ.injective
theorem lMB(z c:K):value z (C c)=Polynomial.C c:=by
 rw[dOi,aAM,finSuccEquiv_apply,eval₂Hom_C,RingHom.comp_apply,Polynomial.map_C]
 simp[point]
theorem lMC(z:K)(i:Fin 2):
  value z (MvPolynomial.X i.succ)=Polynomial.C (coord i z):=by
 rw[dOi,aAM,finSuccEquiv_X_succ,Polynomial.map_C]
 simp[point,coord]
theorem lDU(i:Fin 2)(z:K)(P:dNu):
  value z (pin i.succ (coord i z) P)=value z P:=by
 suffices he:(value z).comp (pin i.succ (coord i z))=value z by
  exact DFunLike.congr_fun he P
 apply MvPolynomial.ringHom_ext
 · intro c;simp
 intro j
 rw[RingHom.comp_apply,lLb]
 split_ifs with h
 · subst j;rw[lMB,lMC]
 rfl
theorem pick(i:Fin 2)(hn:P≠0)(hp:thin 8 P)(s:Finset K)
  (hl:133021931750570104≤ s.card):
  ∃a b:K,a≠b∧pin i.succ a P≠0∧pin i.succ b P≠0:=by
 let B:=s.filter fun z=>value z P=0
 have hh:B.card≤8+p*8:=hp.few Dp hn s
 have hx:1<(s \ B).card:=by
  rw[card_sdiff_of_subset (show B⊆s from filter_subset ..)]
  unfold p at hh;omega
 have hne (z:K) (hz:z∈s \ B):pin i.succ (coord i z) P≠0:=by
  intro h
  have he:=lDU i z P
  rw[h,map_zero] at he
  exact(mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,he.symm⟩)
 obtain⟨a,ha,b,hb,hab⟩:=one_lt_card.mp hx
 exact⟨_,_,(lJI i).ne hab,hne a ha,hne b hb⟩
end
end abk.a5m.cfN
end
end
section
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{u:dNw}{f:a5j}{s:Finset K}
variable{a b d m n B H r:ℕ}
open cfN
variable{P Q R:dNu}{F G L:ahI}{i:I}
section
theorem term(e:lI4)(a:K):
  monomial e a=C a*(MvPolynomial.X 0^e 0*(MvPolynomial.X 1^e 1*(MvPolynomial.X 2^e 2*(MvPolynomial.X 3^e 3*MvPolynomial.X 4^e 4)))):=by
 rw[monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
 simp[Fin.prod_univ_succ]
theorem up_down(h:abo values 0 F):up (down F)=F:=by
 rw[F.as_sum,map_sum,map_sum]
 refine sum_congr rfl ?_
 intro e he
 have hw:=h e he
 rw[lMA] at hw
 have hl:e 3=0:=by omega
 have hr:e 4=0:=by omega
 simp[term e,hl,hr,up,down]
theorem lMw(hp:Primitive P Q R)(he:row P Q R=F*G)
  (hf:abo values 0 F):IsUnit F:=by
 have h₁:F∣up P:=by
  rw[←lLG P Q R,he,pderiv_mul,independent hf 3 (.inl rfl),zero_mul,zero_add]
  exact dvd_mul_right _ _
 have h₂:F∣up Q:=by
  rw[←lLF P Q R,he,pderiv_mul,independent hf 4 (.inr rfl),zero_mul,zero_add]
  exact dvd_mul_right _ _
 have h₃:down F∣R:=by
  rw[←dvd_neg,←lLA P Q R,he,map_mul]
  exact dvd_mul_right _ _
 have hi:=hp (down F) (by simpa only[down_up] using map_dvd down h₁)
  (by simpa only[down_up] using map_dvd down h₂) h₃
 rw[←up_down hf]
 exact hi.map up
theorem row_add(h:Reduced P Q R)(he:row P Q R=F*G):
  weightedTotalDegree values F+weightedTotalDegree values G=1:=by
 have hn:F*G≠0:=he ▸ lLB h.lp Q R
 rw[←lHG (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),←he,lLE h.lp]
theorem lLC(h:Reduced P Q R)(hn:F≠0)(hf:abo values 0 F):
  ¬row P Q R∣F:=by
 rintro ⟨G,hg⟩
 have hg':G≠0:=right_ne_zero_of_mul (hg ▸ hn:row P Q R*G≠0)
 have hl:=lHF.mp hf
 rw[hg,lHG (lLB h.lp Q R) hg',lLE h.lp] at hl
 omega
theorem lLD(h:Reduced P Q R):Prime (row P Q R):=by
 rw[←irreducible_iff_prime,irreducible_iff]
 refine⟨fun he=>lLC h (one_ne_zero:(1:ahI)≠0) abo.one he.dvd,?_⟩
 intro F G he
 have hc:=row_add h he
 rcases (show weightedTotalDegree values F≤0∨weightedTotalDegree values G≤0
  from by omega) with hf|hg
 · exact .inl (lMw h.prim he (lHF.mpr hf))
 · exact .inr (lMw h.prim (he.trans (mul_comm ..)) (lHF.mpr hg))
end
section
open lI3 (Series ajz jet)
open a6J.a6M (p σ dN5)
variable{z:K}{e:lI4}
section
def run(f:a5j)(z:K):ahI →+* Polynomial K:=
 eval₂Hom Polynomial.C ![Polynomial.X,Polynomial.C z,Polynomial.C (σ z),f z,dN5 f z]
def pack:dNu →+* Series:=
 eval₂Hom (C.comp Polynomial.C) ![C Polynomial.X,MvPolynomial.X (some 0),MvPolynomial.X (some 1)]
def embed:Series →+* ahI:=
 eval₂Hom (Polynomial.eval₂RingHom C (MvPolynomial.X 0))
  (fun i:ajz=>i.elim (MvPolynomial.X 3) (fun j=>if j=0 then MvPolynomial.X 1 else MvPolynomial.X 2))
theorem lJ2(P:dNu):embed (pack P)=up P:=by
 suffices embed.comp pack=up from DFunLike.congr_fun this P
 apply MvPolynomial.ringHom_ext
 · intro c;simp[pack,embed,up]
 · intro i;fin_cases i<;>simp[pack,embed,up]
theorem lLH(f:a5j)(z:K):
  (run f z).comp (Polynomial.eval₂RingHom C (MvPolynomial.X 0))=RingHom.id (Polynomial K):=by
 apply Polynomial.ringHom_ext
 · intro c;simp[run]
 · simp[run]
theorem lLJ(f:a5j)(z:K)(q:Series):
  run f z (embed q)=eval (jet f z) q:=by
 suffices (run f z).comp embed=eval (jet f z) from DFunLike.congr_fun this q
 apply MvPolynomial.ringHom_ext
 · intro c
   rw[RingHom.comp_apply,embed,eval₂Hom_C,eval_C]
   exact DFunLike.congr_fun (lLH f z) c
 · rintro (_|j)
   · simp[run,embed,jet]
   · fin_cases j
     · change run f z (embed (MvPolynomial.X (some 0)))=eval (jet f z) (MvPolynomial.X (some 0))
       have he:jet f z (some 0)=Polynomial.C z:=by rw[jet,ite_eq_left rfl]
       rw[eval_X,he]
       simp[run,embed]
     · have he:jet f z (some 1)=Polynomial.C (σ z):=by
        rw[jet,ite_eq_right Dp]
        exact congrArg Polynomial.C (frobenius_def p z).symm
       change run f z (embed (MvPolynomial.X (some 1)))=eval (jet f z) (MvPolynomial.X (some 1))
       rw[eval_X,he]
       simp[run,embed]
theorem lLM(f:a5j)(z:K)(P:dNu):run f z (up P)=value z P:=by
 suffices (run f z).comp up=value z from DFunLike.congr_fun this P
 apply MvPolynomial.ringHom_ext
 · intro c;simp[run,up,lMB]
 · intro i
   induction i using Fin.cases with
   | zero=>
    rw[RingHom.comp_apply,dOi,aAM,finSuccEquiv_X_zero,Polynomial.map_X]
    simp[run,up]
   | succ i=>
    rw[RingHom.comp_apply,lMC]
    fin_cases i<;>simp[up,run,coord]
theorem lLK(h:aAx u f s P Q R)(hz:z∈s):run f z (row P Q R)=0:=by
 rw[row,map_sub,map_add,map_mul,map_mul,lLM,lLM,lLM]
 rw[run,eval₂Hom_X',eval₂Hom_X']
 exact sub_eq_zero.mpr (h.law z hz)
theorem lK9(hp:abo dGM n P):Limits 0 n n (pack P):=by
 have h₀:abo (fun _=>0) 0 P:=by intro i _;simp[Finsupp.weight_eq_sum]
 have hj:abo (fee 1 0 1 0) n (pack P):=by
  apply hp.substitute
  · intro c;simp only[pack,eval₂Hom_C,RingHom.comp_apply];exact abo.const _
  · intro i;fin_cases i<;>simp[pack]
    all_goals first | exact abo.const _ | exact abo.var _
 refine⟨?_,hj,hj.avs _ ?_⟩
 · apply h₀.substitute
   · intro c;simp only[pack,eval₂Hom_C,RingHom.comp_apply];exact abo.const _
   · intro i;fin_cases i<;>simp[pack]
     all_goals first | exact abo.const _ | exact abo.var _
 · rintro (_|j)
   · decide
   · fin_cases j<;>decide
end
section
def arh(u:dNw)(i:I):ahI:=C (u 0 i)+MvPolynomial.X 1*C (u 1 i)
def rise'(u:dNw)(i:I):ahI:=C (σ (u 0 i))+MvPolynomial.X 2*C (σ (u 1 i))
def center(u:dNw)(i:I):ahI →+* ahI:=eval₂Hom C
 ![MvPolynomial.X 0+C (P1.node i),MvPolynomial.X 1,MvPolynomial.X 2,MvPolynomial.X 3+arh u i,MvPolynomial.X 4+rise' u i]
def base:ahI →+* dNt:=eval₂Hom C ![0,MvPolynomial.X 0,MvPolynomial.X 1,0,0]
theorem lJn(u:dNw)(i:I)(P:dNu):
  base (center u i (up P))=lKC (P1.node i) P:=by
 suffices base.comp ((center u i).comp up)=lKC (P1.node i) from DFunLike.congr_fun this P
 apply MvPolynomial.ringHom_ext
 · intro c
   rw[lKG,aAM,finSuccEquiv_apply,eval₂Hom_C,RingHom.comp_apply]
   simp[base,center,up]
 · intro j
   induction j using Fin.cases with
   | zero=>
    rw[lKG,aAM,finSuccEquiv_X_zero]
    simp[base,center,up]
   | succ j=>
    rw[lKG,aAM,finSuccEquiv_X_succ]
    fin_cases j<;>simp[base,center,up]
theorem lJp(hf:abo joint n F)(u:dNw)(i:I):
  abo joint n (center u i F):=by
 apply hf.substitute
 · intro c;simp only[center,eval₂Hom_C];exact abo.const _
 · intro j
   have hx (c:K):abo joint 0 (C c:ahI):=abo.const c
   have ht (a b:K) (l:Fin 5) (hl:joint l=1):
     abo joint 1 (C a+MvPolynomial.X l*C b):=
    ((hx a).mono Dp).add
     (((abo.var l).mul (hx b)).mono (by omega))
   rw[center,eval₂Hom_X']
   fin_cases j
   · exact(abo.var 0).add (hx _)
   · exact abo.var 1
   · exact abo.var 2
   · exact(abo.var 3).add (ht _ _ 1 rfl)
   · exact(abo.var 4).add (ht _ _ 2 rfl)
theorem lJr(u:dNw)(i:I)(a:K)(F:ahI):
  center u i (a•F)=a•center u i F:=by
 rw[smul_eq_C_mul,map_mul,center,eval₂Hom_C,smul_eq_C_mul]
end
end
end abk.a5m.Cut
end
end
end
end GroupLegacyPart126
section GroupLegacyPart127
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
section
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{u:dNw}{f:a5j}{s:Finset K}
variable{a b d m n B H r:ℕ}
open cfN
variable{P Q R:dNu}{F G L:ahI}{i:I}
open lI3 (Series ajz jet)
open a6J.a6M (p σ dN5)
variable{z:K}{e:lI4}
section
theorem lJQ(hd:depth (height 1) 1 F):base F=0:=by
 rw[F.as_sum,map_sum]
 apply sum_eq_zero
 intro e he
 have hx:=hd e he
 rw[ht,one_mul] at hx
 rcases (show e 0≠0∨e 3≠0∨e 4≠0 from by omega) with hv|hv|hv <;>
  simp[term,base,zero_pow hv]
theorem lJR{j:Fin 5}(hj:height 1 j=1)
  (hd:depth (height 1) 2 F):depth (height 1) 1 (pderiv j F):=by
 intro e he
 have hx:e+Finsupp.single j 1∈F.support:=by
  rw[MvPolynomial.mem_support_iff]
  exact left_ne_zero_of_mul (by rw[←coeff_pderiv];exact MvPolynomial.mem_support_iff.mp he)
 have hh:=hd _ hx
 rw[map_add,Finsupp.weight_single,one_smul,hj] at hh
 omega
theorem lJq{j:Fin 5}(hj:j=3∨j=4)(u:dNw)(i:I)(F:ahI):
  pderiv j (center u i F)=center u i (pderiv j F):=by
 have hc (k:Fin 5):pderiv j (center u i (MvPolynomial.X k))=center u i (pderiv j (MvPolynomial.X k)):=by
  rcases hj with rfl|rfl<;>fin_cases k<;>simp[center,arh,rise',pderiv_X]
 induction F using MvPolynomial.induction_on with
 | C a=>simp[center]
 | add U V hu hv=>rw[map_add,map_add,hu,hv,map_add,map_add]
 | mul_X U k hu=>rw[map_mul,pderiv_mul,hu,hc,pderiv_mul,map_add,map_mul,map_mul]
theorem lDO(h:Reduced P Q R):
  ∃e∈(center u i (row P Q R)).support,Finsupp.weight (height 1) e≤1:=by
 by_contra! hn
 have hd:depth (height 1) 2 (center u i (row P Q R)):=hn
 have hi:defect u P Q R i=0:=by
  have hv:=lJQ (F:=center u i (row P Q R)) (fun e he=>
   (show 1≤2 by decide).trans (hd e he))
  rw[row,map_sub,map_add,map_mul,map_mul,map_sub,map_add,map_mul,map_mul,
   lJn,lJn,lJn] at hv
  simpa[defect,base,center,arh,rise',feed,feed'] using hv
 have hy:=lJQ (lJR (j:=3) rfl hd)
 have hw:=lJQ (lJR (j:=4) rfl hd)
 rw[lJq (.inl rfl),lLG,lJn] at hy
 rw[lJq (.inr rfl),lLF,lJn] at hw
 have hr:=((h.prim.site (P1.node i)).resolve_left (not_not.mpr hy)).resolve_left
  (not_not.mpr hw)
 rw[defect,hy,hw,zero_mul,zero_mul,add_zero,zero_sub,neg_eq_zero] at hi
 exact hr hi
theorem lKB(h:Reduced P Q R)
  (hg:G∈box 1 6 5 H)
  (hd:depth (height 1) 7 (center u i (row P Q R)*G)):G=0:=by
 obtain⟨e,he,hw⟩:=lDO (u:=u) (i:=i) h
 have ho:=lHQ (m:=6) he hw hd
 by_contra hn
 obtain⟨x,hx⟩:=support_nonempty.mpr hn
 have hl:=ho x hx
 rw[ht] at hl
 exact(not_lt_of_ge hl) (((mem_restrictSupport_iff K).mp hg hx).1)
end
section
instance lLY:Fintype ↥(slots d n B H):=Fintype.ofEquiv _ (lKy d n B H).symm
abbrev lIZ(r:ℕ):= ↥(Source r)×(I→ ↥(lI8 r))
abbrev kCn(r:ℕ):= ↥(slots 1 7 6 (budget r))→K
abbrev lI7(r:ℕ):=I→kCn r
theorem lKx(r:ℕ):finrank K (kCn r)=lwM r:=by
 rw[finrank_pi]
 exact(finrank_eq_card_basis (basisRestrictSupport K (slots 1 7 6 (budget r)))).symm.trans
  (size 1 7 6 _)
theorem agE(hl:1≤r)(hr:r≤16):
  finrank K (lI7 r)+finrank K (lI0 r)<finrank K (lIZ r):=by
 have many (M:Type) [AddCommGroup M] [Module K M] [Module.Finite K M]:
   finrank K (I→M)=262144*finrank K M:=by
  rw[finrank_pi_fintype,sum_const,smul_eq_mul,card_univ,IRSProfile.card_index]
 rw[finrank_prod,many (kCn r),many ↥(lI8 r)]
 simp only[lKx,lI0,lI8,Source,size]
 exact aas hl hr
def lJP(u:dNw)(L:ahI)(r:ℕ)(i:I):lIZ r →ₗ[K] ahI where
 toFun x:=center u i x.1.val-center u i L*(x.2 i).val
 map_add' x y:=by simp[mul_add];abel
 map_smul' c x:=by simp[lJr,smul_sub]
def coefficients(r:ℕ):ahI →ₗ[K] kCn r where
 toFun F e:=F.coeff e.val
 map_add' F G:=by funext e;exact map_add (coeffAddMonoidHom e.val) F G
 map_smul' c F:=by funext e;exact coeff_smul _ _ _
def avw(u:dNw)(L:ahI)(r:ℕ):lIZ r →ₗ[K] lI7 r:=
 LinearMap.pi fun i=>(coefficients r).comp (lJP u L r i)
def lKj(r:ℕ):lIZ r →ₗ[K] ahI:=
 (Source r).subtype.comp (LinearMap.fst _ _ _)
theorem lKA(hr:weightedTotalDegree joint L=r)(hle:r≤16)
  {x:lIZ r}(hx:x∈LinearMap.ker (avw u L r))(i:I):
  depth (height 1) 7 (lJP u L r i x):=by
 have h:r≤budget r:=by unfold budget;omega
 have htot:∀e∈(lJP u L r i x).support,Finsupp.weight joint e≤budget r:=by
  have hf:=((aF8 (by decide:0<aid)).mp x.1.property).2.2
  have hg:=((aF8 (by decide:0<6)).mp (x.2 i).property).2.2
  have hc:abo joint r L:=lHF.mpr hr.le
  exact(lJp hf u i).sub (((lJp hc u i).mul hg).mono (by omega))
 intro e he
 by_contra! hn'
 rw[ht,one_mul] at hn'
 have hh:=htot e he
 rw[both] at hh
 have hs:e∈slots 1 7 6 (budget r):=⟨by omega,by omega,hh⟩
 have hz:=LinearMap.mem_ker.mp hx
 exact MvPolynomial.mem_support_iff.mp he (congrFun (congrFun hz i) ⟨e,hs⟩)
end
section
def lLx(u:dNw)(L F:ahI):= ∀i:I, ∃G:ahI,
 depth (height 1) 7 (center u i F-center u i L*G)
theorem lMv(h:Reduced P Q R)(hr:weightedTotalDegree joint (row P Q R)=r)
  (x:lIZ r)(hx:x∈LinearMap.ker (avw u (row P Q R) r))
  (hz:lKj r x=0):x=0:=by
 have h₀:x.1.val=0:=hz
 refine Prod.ext (Subtype.ext h₀) (funext fun i=>Subtype.ext ?_)
 have hd:=lKA hr (hr ▸ lKt h) hx i
 change depth _ _ (center u i x.1.val-_*(x.2 i).val) at hd
 rw[h₀,map_zero,zero_sub] at hd
 exact lKB (u:=u) (i:=i) h (x.2 i).property
  (fun e he=>hd e (by rwa[support_neg]))
theorem interpolate(u:dNw)(h:Reduced P Q R)(hl:21905≤dOk P Q):
  ∃F∈Source (weightedTotalDegree joint (row P Q R)),
   ¬ (row P Q R∣F)∧lLx u (row P Q R) F:=by
 let r:=weightedTotalDegree joint (row P Q R)
 have hp:=lKu h.lp Q R
 have hh:=lKt h
 obtain⟨x,hx,hn⟩:=select (avw u (row P Q R) r) (lKj r)
  (lMv h rfl) (agE hp hh) (row P Q R)
 refine⟨x.1.val,x.1.property,?_,fun i=>⟨(x.2 i).val,lKA rfl hh hx i⟩⟩
 rintro ⟨G,he⟩
 exact hn ⟨⟨G,divide h hl rfl x.1.property he⟩,he.symm⟩
end
section
def place(u:dNw)(f:a5j)(z:K)(i:I):ahI →+* Polynomial K:=
 eval₂Hom Polynomial.C ![Polynomial.X-Polynomial.C (P1.node i),Polynomial.C z,
  Polynomial.C (σ z),f z-Polynomial.C (u 0 i+z*u 1 i),
  dN5 f z-Polynomial.C (σ (u 0 i+z*u 1 i))]
theorem lLh(u:dNw)(f:a5j)(z:K)(i:I)(F:ahI):
  place u f z i (center u i F)=run f z F:=by
 suffices (place u f z i).comp (center u i)=run f z from DFunLike.congr_fun this F
 apply MvPolynomial.ringHom_ext
 · intro c;simp[place,center,run]
 · intro j
   fin_cases j<;>simp[place,center,run,arh,rise']
abbrev van(i:I):=Polynomial.X-Polynomial.C (P1.node i)
theorem lJi(hi:i∈zeros u f z):
  van i∣f z-Polynomial.C (u 0 i+z*u 1 i) ∧
  van i∣dN5 f z-Polynomial.C (σ (u 0 i+z*u 1 i)):=by
 have hx:Polynomial.eval (P1.node i) (f z)=u 0 i+z*u 1 i:=
  sub_eq_zero.mp (mem_filter.mp hi).2
 constructor<;>apply Polynomial.dvd_iff_isRoot.mpr <;>
  rw[Polynomial.IsRoot,Polynomial.eval_sub,Polynomial.eval_C]
 · rw[hx,sub_self]
 · rw[dN5,a6J.a6M.conjugate,hx]
   exact sub_self _
theorem auB{F:ahI}(hi:i∈zeros u f z)(hd:depth (height 1) 7 F):
  van i^7∣place u f z i F:=by
 obtain⟨hy,hw⟩:=lJi hi
 rw[F.as_sum,map_sum]
 apply dvd_sum
 intro e he
 have hb:=hd e he
 rw[ht,one_mul] at hb
 refine(pow_dvd_pow (van i) hb).trans ?_
 rw[pow_add,pow_add,term]
 simp only[place,map_mul,map_pow,eval₂Hom_C,eval₂Hom_X']
 exact dvd_mul_of_dvd_right (mul_dvd_mul dvd_rfl (dvd_mul_of_dvd_right
  (dvd_mul_of_dvd_right (mul_dvd_mul (pow_dvd_pow_of_dvd hy _) (pow_dvd_pow_of_dvd hw _)) _) _)) _
theorem repeated(hi:i∈zeros u f z)(hl:run f z L=0)(ht:lLx u L F):
  van i^7∣run f z F:=by
 obtain⟨G,hg⟩:=ht i
 have hh:=auB hi hg
 rw[map_sub,map_mul,lLh,lLh,hl,zero_mul,sub_zero] at hh
 exact hh
end
section
def lL3(e:lI4)(a:K):Series:=
 C (Polynomial.C a*Polynomial.X^e 0) *
  (MvPolynomial.X (some 0)^e 1*(MvPolynomial.X (some 1)^e 2*MvPolynomial.X none^e 3))
def top(P R:dNu):Series:=pack R-pack P*MvPolynomial.X none
def lJs(P Q R:dNu)(e:lI4)(a:K):Series:=
 lL3 e a*(pack Q^(9-e 4)*top P R^e 4)
def bhD(P Q R:dNu)(F:ahI):Series:=
 ∑e∈F.support,lJs P Q R e (F.coeff e)
theorem lL4(e:lI4)(a:K):Limits (e 3) (e 1+e 2) (e 1+e 2) (lL3 e a):=by
 have h₀:Limits 0 1 1 (MvPolynomial.X (some 0):Series):=
  (Limits.kZr _).mono le_rfl le_rfl Dp
 have h₁:Limits 0 1 1 (MvPolynomial.X (some 1):Series):=Limits.kZr (d:=1) 1
 have h₂:Limits 1 0 0 (MvPolynomial.X none:Series):=Limits.kZt
 exact((((h₀.pow (e 1)).mul ((h₁.pow (e 2)).mul (h₂.pow (e 3)))).mono
  (by simp) (by simp) (by simp))).alo _
theorem lMm(h:abo joint r (row P Q R)):
  Limits 1 r r (top P R):=by
 obtain⟨ha,_,hr⟩:=lLz h
 have hy:Limits 1 0 0 (MvPolynomial.X none:Series):=Limits.kZt
 exact((lK9 hr).mono Dp le_rfl le_rfl).sub
  (((lK9 ha).mul hy).mono le_rfl (by omega) (by omega))
theorem lMd(h:abo joint r (row P Q R))(a:K)
  (he:e 3+e 4≤9)(hj:e 1+e 2+(e 3+e 4)≤budget r)(hr:r≤16)(hl:1≤r):
  Limits 9 180 180 (lJs P Q R e a):=by
 have hq:=lK9 (lLz h).2.1
 have ad3:=(lL4 e a).mul ((hq.pow (9-e 4)).mul ((lMm h).pow (e 4)))
 have hh:(9-e 4)*(r-1)+e 4*r=9*(r-1)+e 4:=by
  have h₀:e 4*r=e 4*(r-1)+e 4:=by
   conv_lhs=>rhs;rw[←Nat.sub_add_cancel hl]
   simp[mul_add]
  rw[h₀,←add_assoc,←add_mul,Nat.sub_add_cancel (by omega)]
 unfold budget at hj
 exact ad3.mono (by simp;omega) (by omega) (by omega)
end
section
theorem lL5(e:lI4)(a:K):
  monomial e a=embed (lL3 e a)*MvPolynomial.X 4^e 4:=by
 rw[term]
 simp[lL3,embed,mul_assoc]
theorem lMn(P R:dNu):embed (top P R)=up R-up P*MvPolynomial.X 3:=by
 rw[top,map_sub,map_mul,lJ2,lJ2]
 simp[embed]
theorem lJG(P Q R:dNu)(a:K)(he:e 4≤9):
  row P Q R∣up Q^9*monomial e a-embed (lJs P Q R e a):=by
 rw[lL5,lJs,map_mul,map_mul,map_pow,map_pow,lJ2]
 have hrow:row P Q R=up Q*MvPolynomial.X 4-embed (top P R):=by
  rw[row,lMn];ring
 have hq:up Q^9=up Q^(9-e 4)*up Q^e 4:=by
  rw[←pow_add,Nat.sub_add_cancel he]
 have heq:up Q^9*(embed (lL3 e a)*MvPolynomial.X 4^e 4) -
   embed (lL3 e a)*(up Q^(9-e 4)*embed (top P R)^e 4) =
   embed (lL3 e a)*up Q^(9-e 4)*((up Q*MvPolynomial.X 4)^e 4-embed (top P R)^e 4):=by
  rw[mul_pow,hq];ring
 rw[heq,hrow]
 exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow ..) _
theorem lJF(P Q R:dNu)(h:abo values 9 F):
  row P Q R∣up Q^9*F-embed (bhD P Q R F):=by
 conv_rhs=>lhs;rhs;rw[F.as_sum]
 rw[mul_sum,bhD,map_sum,←sum_sub_distrib]
 apply dvd_sum
 intro e he
 have hv:=h e he
 rw[lMA] at hv
 exact lJG _ _ _ _ (by omega)
theorem lJt(h:Reduced P Q R)(hc:abo values 9 F)
  (hn:¬row P Q R∣F):bhD P Q R F≠0:=by
 intro he
 have hd:=lJF P Q R hc
 rw[he,map_zero,sub_zero] at hd
 have hp:=lLD h
 rcases hp.dvd_or_dvd hd with hq|hf
 · exact lLC h (lMy h.lq) (lMz Q) (hp.dvd_of_dvd_pow hq)
 exact hn hf
theorem lJu(h:aAx u f s P Q R)(hz:z∈s)(hc:abo values 9 F)
  (he:run f z F=0):eval (jet f z) (bhD P Q R F)=0:=by
 have hd:=map_dvd (run f z) (lJF P Q R hc)
 rw[lLK h hz,zero_dvd_iff,map_sub,map_mul,he,mul_zero,zero_sub,neg_eq_zero,lLJ] at hd
 exact hd
theorem impossible(h:aAx u f s P Q R)(hn:¬row P Q R∣F)
  (hf:F∈box 131071 aid 9 (budget (weightedTotalDegree joint (row P Q R))))
  (hv:∀z∈s,run f z F=0):False:=by
 have hs:=(mem_restrictSupport_iff K).mp hf
 have hc:abo values 9 F:=by
  intro e he;rw[lMA];exact(hs he).2.1
 refine lI3.stop h.family h.aaS (lJt h.red hc hn) ?_
  (fun z hz=>lJu h hz hc (hv z hz))
 unfold bhD
 apply Limits.sum
 intro e he
 exact lMd (lHF.mpr le_rfl) _ (hs he).2.1 (hs he).2.2 (lKt h.red) (lKu h.red.lp Q R)
end
end abk.a5m.Cut
end
end
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.cfN
open MvPolynomial Finset Module ProximityPrize.Benchmark abk.Protocol
open scoped Polynomial Classical
variable{u:dNw}{f g:a5j}{s:Finset K}
variable{ν:Type} [Fintype ν]{w:ν→ℕ}{a b d t h n:ℕ}
open a6J.a6M (p σ)
variable{P Q R:dNu}
open abk.Square
variable{T S W:Line u}
open a6J.a6M (dN5)
section
def side(i:Fin 2)(P Q:dNu):=if i=0 then P else Q
def gap(i:Fin 2)(a:K):dNu:=C a-MvPolynomial.X i.succ
def elim(i:Fin 2)(a b:K)(L G:dNu):=
 gap i b*(pin i.succ b L*pin i.succ a G) -
 gap i a*(pin i.succ a L*pin i.succ b G)
theorem lJ1(i:Fin 2)(a b:K)(L:dNu):
  elim i a b L L=C (b-a)*pin i.succ a L*pin i.succ b L:=by
 rw[elim,gap,gap,map_sub];ring
theorem lKg(i:Fin 2)(a:K)(j:Fin 3):
  degreeOf j (gap i a)≤ if j=i.succ then 1 else 0:=by
 exact(degreeOf_sub_le ..).trans (max_le (by simp) (degreeOf_X ..).le)
theorem lJY(i:Fin 2)(a b:K)(L G:dNu):
  degreeOf 0 (elim i a b L G)≤degreeOf 0 L+degreeOf 0 G:=by
 have hv (x:K):degreeOf 0 (gap i x)≤0:=(lKg ..).trans (by fin_cases i<;>decide)
 have hx (x y:K):degreeOf 0 (gap i x*(pin i.succ x L*pin i.succ y G)) ≤
   degreeOf 0 L+degreeOf 0 G:=by
  apply(degreeOf_mul_le ..).trans
  simpa only[zero_add] using (Nat.add_le_add (hv x)
   ((degreeOf_mul_le ..).trans (Nat.add_le_add (lLf i.succ x L 0) (lLf i.succ y G 0))))
 exact(degreeOf_sub_le ..).trans (max_le (hx b a) (hx a b))
theorem lJZ(i:Fin 2)(a b:K)(L G:dNu):
  degreeOf i.succ (elim i a b L G)≤1:=by
 have hx (x y:K):degreeOf i.succ (gap i x*(pin i.succ x L*pin i.succ y G))≤1:=by
  apply(degreeOf_mul_le ..).trans
  have h:=Nat.add_le_add (lKg i x i.succ)
   (degreeOf_mul_le i.succ (pin i.succ x L) (pin i.succ y G))
  simpa only[lLd,ite_true,add_zero] using h
 exact(degreeOf_sub_le ..).trans (max_le (hx b a) (hx a b))
theorem lJ0(i:Fin 2)(a b:K){L G:dNu}(hl:thin 8 L)(hg:thin 8 G):
  thin 17 (elim i a b L G):=by
 have hx (x y:K):thin 17 (gap i x*(pin i.succ x L*pin i.succ y G)):=by
  have hv:thin 1 (gap i x):=
   ⟨(lKg ..).trans (by split<;>decide),(lKg ..).trans (by split<;>decide)⟩
  have hm:thin 8 (pin i.succ x L):=
   ⟨(lLf ..).trans hl.1,(lLf ..).trans hl.2⟩
  have hn:thin 8 (pin i.succ y G):=
   ⟨(lLf ..).trans hg.1,(lLf ..).trans hg.2⟩
  exact hv.mul (hm.mul hn)
 exact(hx b a).sub (hx a b)
end
section
def slope(i:Fin 2)(u:dNw)(k:I):dNt:=
 if i=0 then C (u 1 k) else C (σ (u 1 k))
theorem shift(i:Fin 2)(a:K)(k:I)(u:dNw)(P Q R:dNu):
  defect u (pin i.succ a P) (pin i.succ a Q) (pin i.succ a R) k +
   lKC (P1.node k) (gap i a)*lKC (P1.node k) (pin i.succ a (side i P Q))*slope i u k =
  pin i a (defect u P Q R k):=by
 rw[gap,map_sub,lKD,lKE]
 simp only[defect,map_mul,map_add,map_sub,commute]
 fin_cases i<;>simp[feed,feed',slope,side]<;>ring
theorem lJX(i:Fin 2)(a b:K)(k:I)(u:dNw)(L P Q R:dNu):
  defect u (elim i a b L P) (elim i a b L Q) (elim i a b L R) k =
   lKC (P1.node k) (gap i b)*lKC (P1.node k) (pin i.succ b L) *
    defect u (pin i.succ a P) (pin i.succ a Q) (pin i.succ a R) k -
   lKC (P1.node k) (gap i a)*lKC (P1.node k) (pin i.succ a L) *
    defect u (pin i.succ b P) (pin i.succ b Q) (pin i.succ b R) k:=by
 simp only[elim,defect,map_sub,map_mul]
 ring
theorem lKR.ab6(he:lKR u f s P Q R)(i:Fin 2)(a b:K):
  let E:=elim i a b (side i P Q)
  lKR u f s (E P) (E Q) (E R):=by
 intro E z hz k hk
 have hv (x:K):=shift i x k u P Q R
 simp only[he z hz k hk,map_zero] at hv
 dsimp only[E]
 rw[lJX,eq_neg_of_add_eq_zero_left (hv a),eq_neg_of_add_eq_zero_left (hv b)]
 ring
theorem lKR.lJS(h:Family u f s)(he:lKR u f s P Q R)
  (hp:degreeOf 0 P≤45475)(hq:degreeOf 0 Q≤45475)
  (hr:degreeOf 0 R≤176546):dNK f s P Q R:=by
 intro z hz
 by_contra hn
 let r:=value z P*f z+value z Q*dN5 f z-value z R
 have hn':r≠0:=sub_ne_zero.mpr hn
 have hd:r.natDegree≤176546:=by
  have ha:=(dOj z P).trans hp
  have hb:=(dOj z Q).trans hq
  have hc:=(dOj z R).trans hr
  have hf:=a6J.dN3 h z hz
  have hg:(dN5 f z).natDegree≤131071:=Polynomial.natDegree_map_le.trans hf
  exact(Polynomial.natDegree_sub_le ..).trans (max_le ((Polynomial.natDegree_add_le ..).trans
   (max_le (Polynomial.natDegree_mul_le.trans (Nat.add_le_add ha hf))
    (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hb hg)))) hc)
 have hx:(zeros u f z).card≤r.natDegree:=by
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn' P1.node.injective.injOn
  intro k hk
  have ha:=sub_eq_zero.mp (show Polynomial.eval (P1.node k) (f z)-(u 0 k+z*u 1 k)=0 from
   (mem_filter.mp hk).2)
  have hq':=congrArg (point z) (he z hz k hk)
  have hya:point z (feed u k)=u 0 k+z*u 1 k:=by simp[point,feed]
  have hyb:point z (feed' u k)=(u 0 k+z*u 1 k)^p:=by
   change _=σ (u 0 k+z*u 1 k)
   simp[point,feed']
  rw[defect,map_sub,map_add,map_mul,map_mul,hya,hyb,map_zero] at hq'
  unfold r dN5
  rw[Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,
   a6J.a6M.conjugate,ha,lJ6,lJ6,lJ6]
  exact hq'
 exact(by decide:¬176547≤176546) ((h.mass z hz).trans (hx.trans hd))
end
section
theorem aAx.balance(h:aAx u f s P Q R){L M N:dNu}
  (hl:thin 17 L)(hm:thin 17 M)(hn:thin 17 N)
  (he:dNK f s L M N):
  L*Q=P*M∧N*Q=R*M∧N*P=R*L:=by
 have ha:thin 25 (L*Q-P*M):=
  (hl.mul h.red.sb).sub (h.red.sa.mul hm)
 have hr:thin 25 (N*Q-R*M):=
  (hn.mul h.red.sb).sub (h.red.sr.mul hm)
 have hv (z:K) (hz:z∈s):
   value z (L*Q-P*M)*f z=value z (N*Q-R*M):=by
  rw[map_sub,map_sub,map_mul,map_mul,map_mul,map_mul,←h.law z hz,←he z hz]
  ring
 obtain⟨h₁,h₂⟩:=lKK h.family h.aaS ha hr hv
 have hp:=sub_eq_zero.mp h₁
 have hq:=sub_eq_zero.mp h₂
 refine⟨hp,hq,mul_right_cancel₀ h.red.lq ?_⟩
 rw[mul_right_comm N P Q,hq,mul_assoc R,mul_assoc R L,hp,mul_comm M P]
theorem aAx.lKp(h:aAx u f s P Q R)(i:Fin 2)(a b:K)
  (he:dOk P Q≤22737):
  let E:=elim i a b (side i P Q)
  E P*Q=P*E Q∧E R*Q=R*E Q∧E R*P=R*E P:=by
 let L:=side i P Q
 have hl:thin 8 L:=by unfold L side;split;exact h.red.sa;exact h.red.sb
 have hd:degreeOf 0 L≤dOk P Q:=by
  unfold L side dOk
  split
  · exact le_max_left ..
  exact le_max_right ..
 apply h.balance (lJ0 i a b hl h.red.sa) (lJ0 i a b hl h.red.sb)
  (lJ0 i a b hl h.red.sr)
 apply(h.aAN.ab6 i a b).lJS h.family
 · exact(lJY ..).trans ((Nat.add_le_add (hd.trans he)
    ((le_max_left ..).trans he)).trans Dp)
 · exact(lJY ..).trans ((Nat.add_le_add (hd.trans he)
    ((le_max_right ..).trans he)).trans Dp)
 exact(lJY ..).trans ((Nat.add_le_add (hd.trans he)
  (h.height.trans (Nat.add_le_add_left he 131071))).trans Dp)
end
section
theorem lLs(h:aAx u f s P Q R)(i:Fin 2)(a b:K)
  (he:dOk P Q≤22737):
  let L:=side i P Q
  let E:=elim i a b L
  E L*P=L*E P∧E L*Q=L*E Q∧E L*R=L*E R:=by
 have hv:=h.lKp i a b he
 dsimp only
 dsimp only at hv
 unfold side at hv ⊢
 split_ifs at hv ⊢ with hi
 · refine⟨mul_comm ..,hv.1,?_⟩
   rw[mul_comm,←hv.2.2,mul_comm]
 · refine⟨?_,mul_comm ..,?_⟩
   · rw[mul_comm,←hv.1,mul_comm]
   rw[mul_comm,←hv.2.1,mul_comm]
theorem lMl(i:Fin 2)(a b:K)(L:dNu):
  degreeOf i.succ (elim i a b L L)=0:=by
 rw[lJ1]
 apply Nat.eq_zero_of_le_zero
 exact(degreeOf_mul_le ..).trans ((Nat.add_le_add (degreeOf_C_mul_le ..) le_rfl).trans
  (by rw[lLd,lLd]))
theorem lLm(i:Fin 2)(a b:K)(L G:dNu)
  (hn:elim i a b L L≠0)(hl:degreeOf i.succ L=0)
  (he:elim i a b L L*G=L*elim i a b L G):
  degreeOf i.succ G≤1:=by
 by_cases hg:G=0
 · simp[hg]
 have ht:=degreeOf_mul_le i.succ L (elim i a b L G)
 rw[←he,degreeOf_mul_eq hn hg,hl,zero_add,lMl,zero_add] at ht
 exact ht.trans (lJZ ..)
theorem aAx.affine(h:aAx u f s P Q R)(he:dOk P Q≤22737)(i:Fin 2):
  degreeOf i.succ (side i P Q)=0∧degreeOf i.succ P≤1∧degreeOf i.succ Q≤1 ∧
  degreeOf i.succ R≤1:=by
 let L:=side i P Q
 have hl:thin 8 L∧L≠0:=by
  unfold L side
  split
  · exact⟨h.red.sa,h.red.lp⟩
  exact⟨h.red.sb,h.red.lq⟩
 obtain⟨a,b,hab,ha,hb⟩:=pick i hl.2 hl.1 s h.aaS
 let E:=elim i a b L
 have hn:E L≠0:=by
  unfold E
  rw[lJ1]
  exact mul_ne_zero (mul_ne_zero ((map_ne_zero_iff C (MvPolynomial.C_injective (Fin 3) K)).mpr
   (sub_ne_zero.mpr hab.symm)) ha) hb
 have hv:=lLs h i a b he
 dsimp only at hv
 have hd:L∣E L:=
  h.red.prim.cancel hl.2 ⟨_,hv.1⟩ ⟨_,hv.2.1⟩ ⟨_,hv.2.2⟩
 obtain⟨D,hD⟩:=hd
 have hdn:D≠0:=right_ne_zero_of_mul (hD ▸ hn:L*D≠0)
 have hz:degreeOf i.succ L=0:=
  Nat.eq_zero_of_le_zero ((dNG hdn hD i.succ).trans_eq (lMl ..))
 exact⟨hz,lLm i a b L P hn hz hv.1,lLm i a b L Q hn hz hv.2.1,
  lLm i a b L R hn hz hv.2.2⟩
end
end abk.a5m.cfN
end
end
end
end GroupLegacyPart127
section GroupLegacyPart128
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
section
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Cut
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{u:dNw}{f:a5j}{s:Finset K}
variable{a b d m n B H r:ℕ}
open cfN
variable{P Q R:dNu}{F G L:ahI}{i:I}
open lI3 (Series ajz jet)
open a6J.a6M (p σ dN5)
variable{z:K}{e:lI4}
theorem lLL(a:K)(e:lI4)(hf:(f z).natDegree≤131071):
  (run f z (monomial e a)).natDegree≤e 0+131071*(e 3+e 4):=by
 have hg:(dN5 f z).natDegree≤131071:=Polynomial.natDegree_map_le.trans hf
 rw[term]
 simp only[run,map_mul,map_pow,eval₂Hom_C,eval₂Hom_X']
 refine(Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_mul_le.trans ?_)
 change ((Polynomial.X:Polynomial K)^e 0).natDegree +
  (Polynomial.C z^e 1*(Polynomial.C (σ z)^e 2*(f z^e 3*dN5 f z^e 4))).natDegree≤_
 rw[Polynomial.natDegree_X_pow]
 refine Nat.add_le_add_left ?_ _
 rw[←map_pow,←map_pow]
 refine(Polynomial.natDegree_C_mul_le ..).trans ((Polynomial.natDegree_C_mul_le ..).trans
  (Polynomial.natDegree_mul_le.trans ?_))
 rw[Polynomial.natDegree_pow,Polynomial.natDegree_pow,mul_comm 131071,add_mul]
 exact Nat.add_le_add (Nat.mul_le_mul_left _ hf) (Nat.mul_le_mul_left _ hg)
theorem lLI(hf:(f z).natDegree≤131071)(hs:F∈Source r):
  (run f z F).natDegree<aid:=by
 rw[F.as_sum,map_sum]
 apply lt_of_le_of_lt _ (show aid-1<aid by decide+kernel)
 apply Polynomial.natDegree_sum_le_of_forall_le
 intro e he
 exact(lLL _ _ hf).trans (Nat.le_sub_one_of_lt (((mem_restrictSupport_iff K).mp hs he).1))
theorem lLN(h:aAx u f s P Q R)(hf:F∈Source r)
  (hm:lLx u (row P Q R) F)(z:K)(hz:z∈s):run f z F=0:=by
 apply k0L (m:=7) P1.node (zeros u f z)
 · intro i hi;exact repeated hi (lLK h hz) hm
 · exact(lLI (a6J.dN3 h.family z hz) hf).trans_le
    (Nat.mul_le_mul_left 7 (h.family.mass z hz))
theorem lKa(h:aAx u f s P Q R):dOk P Q≤21904:=by
 by_contra! hn
 obtain⟨F,hf,hne,hm⟩:=interpolate u h.red hn
 exact impossible h hne hf (lLN h hf hm)
theorem lL2(h:aAx u f s P Q R):dOk P Q≤22737:=
 (lKa h).trans Dp
end abk.a5m.Cut
end
end
section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark abk.Protocol
open a6J.a6M (p σ dN5)
open scoped Classical
variable{u:dNw}{f g h:a5j}{s t:Finset K}{a b n:ℕ}
open cfN
variable{P Q R:dNu}{z:K}{i:I}
section
def lKf(P:dNu):a5j:=fun z=>value z P
theorem hEN(s:Finset K)(P:dNu)(h:degreeOf 1 P+degreeOf 2 P≤a):
  Cost s a (lKf P):=by
 apply Cost.of_coeff
 intro i
 let T:=(aAM P).coeff i
 have hd:T.totalDegree≤a:=by
  apply Finset.sup_le
  intro e he
  have h₀:e 0≤degreeOf 1 P:=(le_degreeOf_of_mem_support 0 he).trans
   (degreeOf_coeff_finSuccEquiv P 0 i)
  have h₁:e 1≤degreeOf 2 P:=(le_degreeOf_of_mem_support 1 he).trans
   (degreeOf_coeff_finSuccEquiv P 1 i)
  change Finsupp.degree e≤_
  rw[Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum]
  simpa[Fin.sum_univ_succ] using (Nat.add_le_add h₀ h₁).trans h
 let j:Fin 2→Fin 6:= ![0,1]
 refine⟨rename j T,(totalDegree_rename_le ..).trans hd,?_⟩
 intro z hz
 have he:orbit z ∘ j= ![z,σ z]:=by
  funext k
  fin_cases k
  · exact first z
  · exact second z
 change _=(value z P).coeff i
 rw[eval_rename,he,dOi,Polynomial.coeff_map]
 rfl
theorem affine(h:aAx u f s P Q R):degreeOf 1 P=0∧degreeOf 2 P≤1 ∧
  degreeOf 1 Q≤1∧degreeOf 2 Q=0∧degreeOf 1 R≤1∧degreeOf 2 R≤1:=by
 have ha:=h.affine (Cut.lL2 h) 0
 have hb:=h.affine (Cut.lL2 h) 1
 exact⟨ha.1,hb.2.1,ha.2.2.1,hb.1,ha.2.2.2,hb.2.2.2⟩
theorem lKY(h:aAx u f s P Q R):
  (s.filter (fun z=>det (lKf P) (lKf Q) z≠0)).card≤level:=by
 obtain⟨h₁,h₂,h₃,h₄,h₅,h₆⟩:=affine h
 exact bdI h.family (hEN s _ (by omega)) (hEN s _ (by omega))
  (hEN s R (by omega)) h.law
end
section
def regular(P:dNu)(z:K):=value z P≠0∧(value z P).natDegree=degreeOf 0 P
def dNL(s:Finset K)(P:dNu):=s.filter fun z=> ¬regular P z
theorem dNM(h:thin 1 P)(hn:P≠0)(s:Finset K):
  (dNL s P).card≤1+p*1:=by
 let j:=degreeOf 0 P
 let r:=(aAM P).coeff j
 have h₀:degreeOf 0 r≤1:=(degreeOf_coeff_finSuccEquiv P 0 j).trans h.1
 have h₁:degreeOf 1 r≤1:=(degreeOf_coeff_finSuccEquiv P 1 j).trans h.2
 have hr:r≠0:=by
  have hl:aAM P≠0:=(map_ne_zero_iff _ aAM.injective).mpr hn
  unfold r j
  rw[←natDegree_finSuccEquiv]
  exact Polynomial.leadingCoeff_ne_zero.mpr hl
 have he:encode r≠0:=fun h=>hr (dNO r (h₀.trans_lt Dp) h)
 refine le_trans ?_ ((dNN r).trans (Nat.add_le_add h₀ (Nat.mul_le_mul_left _ h₁)))
 apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero he Function.injective_id.injOn
 intro z hz
 change ((Polynomial.evalRingHom z).comp encode) r=0
 rw[dN2]
 by_contra hne
 have hc:(value z P).coeff j≠0:=by rw[dOi,Polynomial.coeff_map];exact hne
 exact(mem_filter.mp hz).2 ⟨fun h=>hc (by rw[h,Polynomial.coeff_zero]),
  le_antisymm (dOj z P) (le_of_not_gt fun h=>hc
   (Polynomial.coeff_eq_zero_of_natDegree_lt h))⟩
structure Clean(P Q:dNu) (z:K):Prop where
 left:regular P z
 right:regular Q z
 auP:dNE (value z P) 6=dNE (-value z Q) 6
theorem Clean.equal(h:Clean P Q z):degreeOf 0 P=degreeOf 0 Q:=by
 have hl:=(dNF h.left.1 6).2
 have hr:=(dNF (neg_ne_zero.mpr h.right.1) 6).2
 rw[h.auP,h.left.2] at hl
 rw[Polynomial.natDegree_neg,h.right.2] at hr
 omega
theorem clean(h:aAx u f s P Q R):
  ∃t⊆s,117915795889157236≤t.card∧ ∀z∈t,Clean P Q z:=by
 obtain⟨h₁,h₂,h₃,h₄,_⟩:=affine h
 let A:=s.filter (fun z=>det (lKf P) (lKf Q) z≠0)
 let D:=(A ∪ dNL s P) ∪ dNL s Q
 have ha:A.card≤level:=lKY h
 have hb:=dNM ⟨h₁.le.trans Dp,h₂⟩ h.red.lp s
 have hc:=dNM ⟨h₃,h₄.le.trans Dp⟩ h.red.lq s
 have hd:D.card≤level+(1+p*1)+(1+p*1):=
  (card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add ha hb)) hc)
 refine⟨s \ D,sdiff_subset,?_,?_⟩
 · refine le_trans ?_ (le_card_sdiff _ _)
   exact(show 117915795889157236≤133021931750570104-(level+(1+p*1)+(1+p*1))
    by decide+kernel).trans ((Nat.sub_le_sub_right h.aaS _).trans (Nat.sub_le_sub_left hd _))
 intro z hz
 obtain⟨hs,hn⟩:=mem_sdiff.mp hz
 unfold D at hn
 simp only[mem_union,A,dNL,mem_filter,hs,true_and,not_or,not_not] at hn
 exact⟨hn.1.2,hn.2,sub_eq_zero.mp hn.1.1⟩
theorem aCc(h:aAx u f s P Q R):degreeOf 0 P=degreeOf 0 Q:=by
 obtain⟨t,_,ht,hc⟩:=clean h
 obtain⟨z,hz⟩:=card_pos.mp (lt_of_lt_of_le Dp ht)
 exact(hc z hz).equal
end
section
theorem lLe(h:degreeOf 1 P=0)(c:K):pin 1 c P=P:=by
 rw[P.as_sum,map_sum]
 refine sum_congr rfl ?_
 intro e he
 have h₁:e 1=0:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support _ he).trans_eq h)
 rw[monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
 simp[Fin.prod_univ_succ,h₁]
def num(f:a5j)(Q R:dNu)(z c:K):=
 value z (pin 1 c R)-value z (pin 1 c Q)*dN5 f z
theorem lMI(h:aAx u f s P Q R):dOk P Q=degreeOf 0 P:=by
 rw[dOk,←aCc h,max_self]
theorem lK2(h:aAx u f s P Q R)(hz:z∈s)(c:K):
  (num f Q R z c).natDegree≤131071+degreeOf 0 P:=by
 have hd:=h.height
 rw[lMI h] at hd
 have hg:(dN5 f z).natDegree≤131071:=Polynomial.natDegree_map_le.trans
  (a6J.dN3 h.family z hz)
 refine(Polynomial.natDegree_sub_le ..).trans (max_le
  ((dOj _ _).trans ((lLf _ _ _ _).trans hd))
  (Polynomial.natDegree_mul_le.trans ?_))
 rw[add_comm 131071,aCc h]
 exact Nat.add_le_add ((dOj _ _).trans (lLf _ _ _ _)) hg
theorem lK3(h:aAx u f s P Q R)(hz:z∈s)
  (hi:i∈zeros u f z)(c:K):
  Polynomial.eval (P1.node i) (num f Q R z c) =
   Polynomial.eval (P1.node i) (value z P)*(u 0 i+c*u 1 i):=by
 have he:=congrArg (point z) (congrArg (pin 0 c) (h.aAN z hz i hi))
 have hx:point z (pin 0 c (feed u i))=u 0 i+c*u 1 i:=by simp[point,feed]
 have hy:point z (pin 0 c (feed' u i))=(u 0 i+z*u 1 i)^p:=by
  change _=σ (u 0 i+z*u 1 i)
  simp[point,feed']
 have hf:Polynomial.eval (P1.node i) (f z)=u 0 i+z*u 1 i:=
  sub_eq_zero.mp (mem_filter.mp hi).2
 simp only[defect,map_sub,map_add,map_mul,map_zero,hx,hy,←commute] at he
 rw[show(0:Fin 2).succ=1 from rfl,lLe (affine h).1] at he
 rw[num,Polynomial.eval_sub,Polynomial.eval_mul,lJ6,lJ6,lJ6,
  dN5,a6J.a6M.conjugate,hf]
 exact sub_eq_iff_eq_add.mpr (sub_eq_zero.mp he).symm
end
section
open ieG
structure Lift(u:dNw) (f:a5j) (z:K) (L:Polynomial K) where
 U:Polynomial K
 V:Polynomial K
 left:U.natDegree≤131071+L.natDegree
 right:V.natDegree≤131071+L.natDegree
 x:∀i∈zeros u f z,Polynomial.eval (P1.node i) U=Polynomial.eval (P1.node i) L*u 0 i
 y:∀i∈zeros u f z,Polynomial.eval (P1.node i) V=Polynomial.eval (P1.node i) L*u 1 i
def lift(h:aAx u f s P Q R)(hz:z∈s)(hp:regular P z):
  Lift u f z (value z P) where
 U:=num f Q R z 0
 V:=num f Q R z 1-num f Q R z 0
 left:=(lK2 h hz _).trans_eq (by rw[hp.2])
 right:=(Polynomial.natDegree_sub_le ..).trans
  ((max_le (lK2 h hz 1) (lK2 h hz 0)).trans_eq (by rw[hp.2]))
 x i hi:=by rw[lK3 h hz hi,zero_mul,add_zero]
 y i hi:=by
  rw[Polynomial.eval_sub,lK3 h hz hi,lK3 h hz hi,one_mul,zero_mul,add_zero,
   mul_add,add_sub_cancel_left]
variable{L U V:Polynomial K}
theorem small_quot(hl:L≠0)(hd:(L*U).natDegree≤131071+L.natDegree):
  U.natDegree≤131071:=by
 by_cases hu:U=0
 · simp[hu]
 rw[Polynomial.natDegree_mul hl hu] at hd
 omega
theorem lJ8(hl:L≠0)(hd:U.natDegree≤131071+L.natDegree)
  (hc:∀i∈zeros u f z,Polynomial.eval (P1.node i) L≠0)
  (w:I→K)
  (he:∀i∈zeros u f z,Polynomial.eval (P1.node i) U=Polynomial.eval (P1.node i) L*w i)
  (hv:L∣U):kW0 P1.node w P1.k (zeros u f z):=by
 obtain⟨g,rfl⟩:=hv
 refine⟨g,(Polynomial.natDegree_le_iff_degree_le.mp (small_quot hl hd)).trans_lt
  (WithBot.coe_lt_coe.mpr Dp),?_⟩
 intro i hi
 apply mul_left_cancel₀ (hc i hi)
 rw[←Polynomial.eval_mul,he i hi]
theorem Lift.bad(W:Lift u f z L)(h:Family u f s)(hz:z∈s)
  (hl:L≠0)(hc:∀i∈zeros u f z,Polynomial.eval (P1.node i) L≠0)
  (ha:L∣W.U)(hb:L∣W.V):False:=
 h.bad z hz ⟨lJ8 hl W.left hc _ W.x ha,lJ8 hl W.right hc _ W.y hb⟩
theorem positive(h:aAx u f s P Q R):1≤degreeOf 0 P:=by
 obtain⟨t,hs,ht,hc⟩:=clean h
 obtain⟨z,hz⟩:=card_pos.mp (lt_of_lt_of_le Dp ht)
 have hl:=(hc z hz).left
 by_contra! hn
 have he:(value z P).natDegree=0:=hl.2.trans (by omega)
 obtain⟨a,ha⟩:=Polynomial.natDegree_eq_zero.mp he
 have hh:a≠0:=fun h'=>hl.1 (by rw[←ha,h',map_zero])
 have hn':IsUnit (value z P):=ha ▸ (isUnit_iff_ne_zero.mpr hh).map Polynomial.C
 exact(lift h (hs hz) hl).bad h.family (hs hz) hl.1
  (fun i _=>by rw[←ha,Polynomial.eval_C];exact hh) hn'.dvd hn'.dvd
end
section
variable{E:Type} [CommRing E]
section
def collapse:(MvPolynomial (Fin 2) E) →+* Polynomial E:=
 eval₂Hom Polynomial.C ![Polynomial.X,Polynomial.X^p]
def diagonal(z:E):(MvPolynomial (Fin 2) E) →+* E:=eval ![z,z^p]
theorem lJU(z:E):
  (Polynomial.evalRingHom z).comp collapse=diagonal z:=by
 apply MvPolynomial.ringHom_ext
 · intro c;simp[collapse,diagonal]
 · intro i
   fin_cases i<;>simp[collapse,diagonal]
def lLO(m:Fin 2 →₀ ℕ):=m 0+p*m 1
theorem lJx(m:Fin 2 →₀ ℕ)(a:E):
  collapse (monomial m a)=Polynomial.C a*Polynomial.X^lLO m:=by
 unfold collapse
 rw[eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp)]
 simp[Fin.prod_univ_succ,lLO,pow_add,pow_mul]
theorem lJw(r:(MvPolynomial (Fin 2) E)):
  collapse r= ∑m∈r.support,Polynomial.C (r.coeff m)*Polynomial.X^lLO m:=by
 conv_lhs=>rw[r.as_sum,map_sum]
 exact sum_congr rfl (fun m _=>lJx m _)
variable[Nontrivial E]
theorem lJv(r:(MvPolynomial (Fin 2) E)):
  (collapse r).natDegree≤degreeOf 0 r+p*degreeOf 1 r:=by
 rw[lJw]
 apply Polynomial.natDegree_sum_le_of_forall_le
 intro m hm
 refine(Polynomial.natDegree_C_mul_le ..).trans ?_
 rw[Polynomial.natDegree_X_pow]
 exact Nat.add_le_add (degreeOf_le_iff.mp le_rfl _ hm)
  (Nat.mul_le_mul_left _ (degreeOf_le_iff.mp le_rfl _ hm))
theorem lLP(m n:Fin 2 →₀ ℕ)(hm:m 0<p)(hn:n 0<p)
  (he:lLO m=lLO n):m=n:=by
 unfold lLO p at *
 ext i;fin_cases i
 · change m 0=n 0;omega
 · change m 1=n 1;omega
theorem lJy(r:(MvPolynomial (Fin 2) E))(hr:degreeOf 0 r<p)(he:collapse r=0):
  r=0:=by
 apply MvPolynomial.ext
 intro m
 change r.coeff m=0
 by_contra hn
 have hm:=mem_support_iff.mpr hn
 have hx:=congrArg (fun q:Polynomial E=>q.coeff (lLO m)) he
 rw[lJw] at hx
 simp only[Polynomial.finsetSum_coeff,Polynomial.coeff_zero] at hx
 rw[sum_eq_single_of_mem m hm] at hx
 · simp[Polynomial.coeff_C_mul] at hx;exact hn hx
 intro n hne hnm
 have he':lLO m≠lLO n:=by
  intro eq
  exact hnm (lLP m n ((degreeOf_le_iff.mp le_rfl _ hm).trans_lt hr)
   ((degreeOf_le_iff.mp le_rfl _ hne).trans_lt hr) eq).symm
 rw[Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,ite_eq_right he',mul_zero]
end
section
def coef(φ:dNu →+* E):K →+* E:=φ.comp C
def read(φ:dNu →+* E):Polynomial K →+* E:=
 Polynomial.eval₂RingHom (coef φ) (φ (MvPolynomial.X 0))
def an8(φ:dNu →+* E):dNu →+* MvPolynomial (Fin 2) E:=
 eval₂Hom (C.comp (coef φ)) ![C (φ (MvPolynomial.X 0)),MvPolynomial.X 0,MvPolynomial.X 1]
def lMf(φ:dNu →+* E):MvPolynomial (Fin 2) E →+* E:=
 eval ![φ (MvPolynomial.X 1),φ (MvPolynomial.X 2)]
theorem lMg(φ:dNu →+* E)(P:dNu):lMf φ (an8 φ P)=φ P:=by
 suffices (lMf φ).comp (an8 φ)=φ from DFunLike.congr_fun this P
 apply MvPolynomial.ringHom_ext
 · intro c;simp[lMf,an8,coef]
 · intro i;fin_cases i<;>simp[lMf,an8]
theorem realize(φ:dNu →+* E)(z:K)(P:dNu):
  diagonal (coef φ z) (an8 φ P)=read φ (value z P):=by
 suffices (diagonal (coef φ z)).comp (an8 φ)=(read φ).comp (value z)
   from DFunLike.congr_fun this P
 apply MvPolynomial.ringHom_ext
 · intro c;simp[diagonal,an8,lMB,read]
 · intro j
   induction j using Fin.cases with
   | zero=>
    rw[RingHom.comp_apply,RingHom.comp_apply,dOi,aAM,finSuccEquiv_X_zero,
     Polynomial.map_X]
    simp[read,diagonal,an8]
   | succ j=>
    rw[RingHom.comp_apply,RingHom.comp_apply,lMC]
    fin_cases j<;>simp[diagonal,an8,read,coord,σ,frobenius_def]
    rw[←map_pow Polynomial.C,Polynomial.eval₂_C,map_pow]
theorem lKd(φ:dNu →+* E)(P:dNu)(h₁:degreeOf 1 P=0)
  (h₂:degreeOf 2 P=0):an8 φ P=C (φ P):=by
 rw[P.as_sum,map_sum,map_sum,map_sum]
 apply sum_congr rfl
 intro e he
 have hl (i:Fin 3) (hh:degreeOf i P=0):
   e i=0:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support i he).trans_eq hh)
 rw[monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
 simp[Fin.prod_univ_succ,an8,coef,hl 1 h₁,hl 2 h₂]
theorem lKe[Nontrivial E](φ:dNu →+* E)(P:dNu)(i:Fin 2):
  degreeOf i (an8 φ P)≤degreeOf i.succ P:=by
 conv_lhs=>rw[P.as_sum,map_sum]
 apply(degreeOf_sum_le ..).trans
 refine Finset.sup_le ?_
 intro e he
 rw[an8,eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp)]
 simp only[RingHom.comp_apply,Fin.prod_univ_succ,Finset.prod_empty,
  Finset.univ_eq_empty,Fin.isValue,mul_one]
 have hl:=le_degreeOf_of_mem_support i.succ he
 refine(degreeOf_C_mul_le ..).trans ((degreeOf_mul_le ..).trans
  ((Nat.add_le_add (degreeOf_pow_le ..) ((degreeOf_mul_le ..).trans
   (Nat.add_le_add (degreeOf_pow_le ..) (degreeOf_pow_le ..)))).trans ?_))
 fin_cases i<;>simpa[degreeOf_X] using hl
end
section
theorem lKb{D:dNu}(φ:dNu →+* E)(h:aAx u f s P Q R)
  (hd:D∣P)(hd':D∣Q)(hz:φ D=0):
  an8 φ P=0∧an8 φ Q=0:=by
 have ha:degreeOf 1 D=0:=by
  obtain⟨L,he⟩:=hd
  have hx:=(affine h).1
  rw[he,degreeOf_mul_eq (left_ne_zero_of_mul (he ▸ h.red.lp:D*L≠0))
   (right_ne_zero_of_mul (he ▸ h.red.lp:D*L≠0))] at hx
  omega
 have hb:degreeOf 2 D=0:=by
  obtain⟨L,he⟩:=hd'
  have hx:=(affine h).2.2.2.1
  rw[he,degreeOf_mul_eq (left_ne_zero_of_mul (he ▸ h.red.lq:D*L≠0))
   (right_ne_zero_of_mul (he ▸ h.red.lq:D*L≠0))] at hx
  omega
 have hh:=lKd φ D ha hb
 rw[hz,map_zero] at hh
 exact⟨zero_dvd_iff.mp (hh ▸ map_dvd (an8 φ) hd:0∣an8 φ P),
  zero_dvd_iff.mp (hh ▸ map_dvd (an8 φ) hd':0∣an8 φ Q)⟩
theorem lKc[IsDomain E](φ:dNu →+* E)(h:aAx u f s P Q R)
  (hp:an8 φ P=0)(hq:an8 φ Q=0):φ R=0:=by
 have he (z:K) (hz:z∈s):diagonal (coef φ z) (an8 φ R)=0:=by
  have ha:=(realize φ z P).symm
  have hb:=(realize φ z Q).symm
  rw[hp,map_zero] at ha
  rw[hq,map_zero] at hb
  rw[realize,←h.law z hz,map_add,map_mul,map_mul,ha,hb,zero_mul,zero_mul,add_zero]
 have hl:=(lKe φ R 0).trans (affine h).2.2.2.2.1
 have hr:=(lKe φ R 1).trans (affine h).2.2.2.2.2
 rw[←lMg φ R]
 have hv:collapse (an8 φ R)=0:=by
  by_contra hn
  have hc:=Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn
   ((coef φ).injective.injOn (s:=(s:Set K))) (fun z hz=>by
    change ((Polynomial.evalRingHom (coef φ z)).comp collapse) _=0
    rw[lJU,he z hz])
  have hn':=h.aaS.trans (hc.trans
   ((lJv _).trans (Nat.add_le_add hl (Nat.mul_le_mul_left p hr))))
  exact(show ¬133021931750570104≤1+p*1 by decide) hn'
 rw[lJy _ (hl.trans_lt Dp) hv,map_zero]
theorem coprime(h:aAx u f s P Q R):IsRelPrime P Q:=by
 apply(UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors h.red.lp).mpr
 intro D hd hd' hp
 let J:=Ideal.span ({D}:Set dNu)
 haveI:J.IsPrime:=(Ideal.span_singleton_prime hp.ne_zero).mpr hp
 let φ:=Ideal.Quotient.mk J
 have hz:φ D=0:=Ideal.Quotient.eq_zero_iff_mem.mpr
  (Ideal.subset_span (by simp))
 obtain⟨hp',hq'⟩:=lKb φ h hd hd' hz
 have hr:D∣R:=Ideal.mem_span_singleton.mp
  (Ideal.Quotient.eq_zero_iff_mem.mp (lKc φ h hp' hq'))
 exact hp.not_isUnit (h.red.prim D hd hd' hr)
end
section
theorem lKT[IsDomain E]{ι M N:Type} [Fintype ι][DecidableEq ι]
  [AddCommGroup M][AddCommGroup N][Module E M][Module E N]
  (v:Module.Basis ι E M)(w:Module.Basis ι E N)(g:M →ₗ[E] N)
  (hi:Function.Injective g):(LinearMap.toMatrix v w g).det≠0:=by
 apply Matrix.nonsingular_iff_det_ne_zero.mp
 apply Matrix.Nonsingular.of_linearIndependent_col
 apply Matrix.mulVec_injective_iff.mp
 intro x y he
 obtain⟨x,rfl⟩:=v.equivFun.surjective x
 obtain⟨y,rfl⟩:=v.equivFun.surjective y
 rw[Module.Basis.equivFun_apply,Module.Basis.equivFun_apply,
  LinearMap.toMatrix_mulVec_repr,LinearMap.toMatrix_mulVec_repr] at he
 exact congrArg v.equivFun (hi (w.equivFun.injective he))
theorem fQ0[IsDomain E][DecompositionMonoid (Polynomial E)]{F G:Polynomial E}
  (hp:IsRelPrime F G)(hf:F≠0):
  F.resultant G F.natDegree G.natDegree≠0:=by
 rw[Polynomial.resultant, ←Polynomial.toMatrix_sylvesterMap' F G le_rfl le_rfl]
 apply lKT
 rw[←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
 rintro ⟨U,V⟩ he
 have h₀:F*(V:Polynomial E)+G*(U:Polynomial E)=0:=
  congrArg Subtype.val he
 have he':G*(U:Polynomial E)= -(F*(V:Polynomial E)):=
  eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h₀)
 have hd:F∣(U:Polynomial E):=hp.dvd_of_dvd_mul_left
  (he'.symm ▸ dvd_neg.mpr (dvd_mul_right _ _))
 have hu:(U:Polynomial E)=0:=by
  by_contra hne
  have hl:=Polynomial.degree_le_of_dvd hd hne
  rw[Polynomial.degree_eq_natDegree hf] at hl
  exact(not_lt.mpr hl) (Polynomial.mem_degreeLT.mp U.property)
 rw[hu,mul_zero,add_zero] at h₀
 exact Prod.ext (Subtype.ext hu) (Subtype.ext ((mul_eq_zero.mp h₀).resolve_left hf))
def dNH(P Q:dNu):dNt:=
 (aAM P).resultant (aAM Q) (aAM P).natDegree (aAM Q).natDegree
theorem dNI(h:aAx u f s P Q R):dNH P Q≠0:=by
 apply fQ0
 · intro d hd hd'
   have hp:aAM.symm d∣P:=by simpa using map_dvd aAM.symm hd
   have hq:aAM.symm d∣Q:=by simpa using map_dvd aAM.symm hd'
   simpa using ((coprime h) hp hq).map aAM
 · exact(map_ne_zero_iff aAM aAM.injective).mpr h.red.lp
end
end
end abk.a5m.Orbit
end
end
end
end GroupLegacyPart128
section GroupLegacyPart129
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark abk.Protocol
open a6J.a6M (p σ dN5)
open scoped Classical
variable{u:dNw}{f g h:a5j}{s t:Finset K}{a b n:ℕ}
open cfN
variable{P Q R:dNu}{z:K}{i:I}
variable{E:Type} [CommRing E]
section
theorem dNA(j:Fin 2)(F G:Polynomial dNt)(m n B D:ℕ)
  (hf:∀i,degreeOf j (F.coeff i)≤B)(hg:∀i,degreeOf j (G.coeff i)≤D):
  degreeOf j (F.resultant G m n)≤ m*D+n*B:=by
 let A:=F.sylvester G m n
 have hl (i:Fin (m+n)) (l:Fin m):degreeOf j (A i (l.castAdd n))≤D:=by
  simp only[A,Polynomial.sylvester,Matrix.of_apply,Fin.addCases_left]
  split
  · apply hg
  · simp
 have hr (i:Fin (m+n)) (l:Fin n):degreeOf j (A i (l.natAdd m))≤B:=by
  simp only[A,Polynomial.sylvester,Matrix.of_apply,Fin.addCases_right]
  split
  · apply hf
  · simp
 change degreeOf j A.det≤_
 rw[Matrix.det_apply]
 apply(degreeOf_sum_le _ _ _).trans
 apply Finset.sup_le
 intro π _
 have hp:degreeOf j (∏i,A (π i) i)≤ m*D+n*B:=by
  apply(degreeOf_prod_le j Finset.univ _).trans
  rw[Fin.sum_univ_add]
  have h₁: ∑l:Fin m,degreeOf j (A (π (l.castAdd n)) (l.castAdd n))≤ ∑_l:Fin m,D:=
   Finset.sum_le_sum fun l _=>hl _ l
  have h₂: ∑l:Fin n,degreeOf j (A (π (l.natAdd m)) (l.natAdd m))≤ ∑_l:Fin n,B:=
   Finset.sum_le_sum fun l _=>hr _ l
  simpa only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]
   using Nat.add_le_add h₁ h₂
 rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hh | hh <;>
  simpa[hh,degreeOf_neg] using hp
theorem dNJ(h:aAx u f s P Q R):
  degreeOf 0 (dNH P Q)≤22737∧degreeOf 1 (dNH P Q)≤22737:=by
 obtain⟨ha,hb,hc,hd,_⟩:=affine h
 have hw:=Cut.lL2 h
 unfold dOk at hw
 constructor
 · refine(dNA _ _ _ _ _ 0 1
    (fun i=>(degreeOf_coeff_finSuccEquiv P 0 i).trans ha.le)
    (fun i=>(degreeOf_coeff_finSuccEquiv Q 0 i).trans hc)).trans ?_
   rw[mul_zero,add_zero,mul_one,natDegree_finSuccEquiv]
   exact(le_max_left ..).trans hw
 · refine(dNA _ _ _ _ _ 1 0
    (fun i=>(degreeOf_coeff_finSuccEquiv P 1 i).trans hb)
    (fun i=>(degreeOf_coeff_finSuccEquiv Q 1 i).trans hd.le)).trans ?_
   rw[mul_zero,zero_add,mul_one,natDegree_finSuccEquiv]
   exact(le_max_right ..).trans hw
theorem dNy(hc:Clean P Q z)(hd:point z (dNH P Q)≠0):
  IsCoprime (value z P) (value z Q):=by
 by_contra hn
 have hz:=Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hc.left.1,hn⟩
 rw[hc.left.2,hc.right.2,←natDegree_finSuccEquiv,←natDegree_finSuccEquiv,
  dOi,dOi,Polynomial.resultant_map_map] at hz
 exact hd hz
end
section
structure Clear(P Q:dNu) (z:K)  : Prop extends Clean P Q z where
 rel:IsCoprime (value z P) (value z Q)
theorem lJM{L:Polynomial K}(h:Polynomial.eval (P1.node i) L≠0)(n:ℕ):
  Polynomial.eval (P1.node i) (dNE L n)≠0:=by
 induction n with
 | zero=>rw[dNE,Polynomial.eval_one];exact one_ne_zero
 | succ n ih=>
  rw[dNE,Polynomial.eval_mul]
  apply mul_ne_zero h
  change Polynomial.eval (P1.node i) ((dNE L n).map σ)≠0
  rw[a6J.a6M.conjugate]
  exact pow_ne_zero _ ih
theorem Clear.lKX(h:Clear P Q z)(i:I):
  Polynomial.eval (P1.node i) (value z P)≠0 ∧
  Polynomial.eval (P1.node i) (value z Q)≠0:=by
 have he:Polynomial.eval (P1.node i) (dNE (value z P) 6)≠0:=by
  by_contra hn
  have hp:Polynomial.eval (P1.node i) (value z P)=0:=by
   by_contra hh
   exact lJM hh 6 hn
  have hq:Polynomial.eval (P1.node i) (value z Q)=0:=by
   by_contra hh
   rw[h.auP] at hn
   exact lJM (L:= -value z Q) (by rw[Polynomial.eval_neg];exact neg_ne_zero.mpr hh) 6 hn
  obtain⟨a,b,hb⟩:=h.rel
  have h₀:=congrArg (Polynomial.eval (P1.node i)) hb
  rw[Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,hp,hq,mul_zero,mul_zero,
   add_zero,Polynomial.eval_one] at h₀
  exact zero_ne_one h₀
 constructor
 · rw[dNE,Polynomial.eval_mul] at he
   exact left_ne_zero_of_mul he
 rw[h.auP,dNE,Polynomial.eval_mul,Polynomial.eval_neg] at he
 exact neg_ne_zero.mp (left_ne_zero_of_mul he)
theorem clear(h:aAx u f s P Q R):
  ∃t⊆s,117867350016967378≤t.card∧ ∀z∈t,Clear P Q z:=by
 obtain⟨t,hs,ht,hc⟩:=clean h
 let D:=t.filter (fun z=>point z (dNH P Q)=0)
 obtain⟨ha,hb⟩:=dNJ h
 have he:encode (dNH P Q)≠0:=
  fun hn=>dNI h (dNO _ (ha.trans_lt Dp) hn)
 have hd:D.card≤22737+p*22737:=by
  refine le_trans ?_ ((dNN _).trans (Nat.add_le_add ha (Nat.mul_le_mul_left _ hb)))
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero he Function.injective_id.injOn
  intro z hz
  change ((Polynomial.evalRingHom z).comp encode) (dNH P Q)=0
  rw[dN2]
  exact(mem_filter.mp hz).2
 refine⟨t \ D,Subset.trans sdiff_subset hs,le_trans ?_ (le_card_sdiff _ _),?_⟩
 · exact(show 117867350016967378≤117915795889157236-(22737+p*22737)
    by decide+kernel).trans ((Nat.sub_le_sub_right ht _).trans (Nat.sub_le_sub_left hd _))
 intro z hz
 obtain⟨hm,hn⟩:=mem_sdiff.mp hz
 exact⟨hc z hm,dNy (hc z hm) (fun he=>hn (mem_filter.mpr ⟨hm,he⟩))⟩
end
end abk.a5m.Orbit
end
end
section
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.lI3
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark abk.Protocol
open scoped Polynomial Classical
variable{u:dNw}{f:a5j}{s:Finset K}{b a j:ℕ}
variable{H B:ℕ}
namespace Recover
variable{m n d e ℓ:ℕ}
section
open Matrix
theorem lLp{ι:Type} [Fintype ι]{q:ι→lI2}{A C:ι→ℕ}
  (h:∀i,Limits (A i) (C i) (C i) (q i)):
  Limits (∑i,A i) (∑i,C i) (∑i,C i) (∏i,q i):=
 ⟨abo.prod fun i _=>(h i).label,abo.prod fun i _=>(h i).jets,
  abo.prod fun i _=>(h i).index⟩
theorem lJT{ι:Type} [Fintype ι][DecidableEq ι](M:Matrix ι ι lI2)
  {A C:ι→ℕ}(h:∀i j,Limits (A j) (C j) (C j) (M i j)):
  Limits (∑i,A i) (∑i,C i) (∑i,C i) M.det:=by
 rw[det_apply']
 refine Limits.sum fun π _=> ?_
 have hp:=lLp (fun i=>h (π i) i)
 rw[←map_intCast (MvPolynomial.C (σ:=ajz) (R:=Generic))]
 exact hp.alo _
theorem ajq{M:Type} [AddCommGroup M][Module Generic M]
  {ι:Type} [Fintype ι][DecidableEq ι](v:Module.Basis ι Generic M)
  (q:Matrix ι ι lI2)(x:At)(L:M →ₗ[Generic] M)
  (he:∀i j,eval x (q i j)=v.repr (L (v j)) i):
  eval x q.det≠0↔Function.Injective L:=by
 have hd:(eval x).mapMatrix q=LinearMap.toMatrix v v L:=by
  ext i j
  exact(he i j).trans (LinearMap.toMatrix_apply ..).symm
 rw[RingHom.map_det,hd]
 refine⟨fun h=> ?_,Orbit.lKT _ _ _⟩
 have hi:=Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
  (isUnit_iff_ne_zero.mpr h))
 intro y z hy
 apply v.equivFun.injective
 apply hi
 rw[Module.Basis.equivFun_apply,Module.Basis.equivFun_apply,LinearMap.toMatrix_mulVec_repr,
  LinearMap.toMatrix_mulVec_repr,hy]
end
section
def ajh(f:a5j)(A B:ℕ)(u:K→Generic):=
 ∃q:lI2,Limits A B B q∧ ∀z:K,eval (j4k f z) q=u z
theorem combine{ι:Type} [Fintype ι](L:(ι→Generic) →ₗ[Generic] Generic)
  {u:K→ι→Generic}(h:∀i,ajh f a b (fun z=>u z i)):
  ajh f a b (fun z=>L (u z)):=by
 choose q hc he using h
 obtain⟨c,hc'⟩:=k0a L
 refine⟨∑i,C (c i)*q i,Limits.sum fun i _=>(hc i).alo _,fun z=> ?_⟩
 dsimp only
 rw[map_sum,hc']
 refine sum_congr rfl fun i _=> ?_
 rw[map_mul,eval_C,he]
theorem minor{M ι R:Type} [AddCommGroup M][Module Generic M]
  [Fintype R][Fintype ι][DecidableEq ι](v:Module.Basis ι Generic M)
  (A B:ι→ℕ)(L:K→M →ₗ[Generic] (R→Generic))
  (h:∀j i,ajh f (A j) (B j) (fun z=>L z (v j) i))
  (w:K)(hi:Function.Injective (L w)):
  ∃q:lI2,Limits (∑i,A i) (∑i,B i) (∑i,B i) q ∧
   eval (j4k f w) q≠0∧ ∀z:K,eval (j4k f z) q≠0→Function.Injective (L z):=by
 obtain⟨g,hg⟩:=(L w).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
 have ent (i j:ι):ajh f (A j) (B j) (fun z=>v.repr (g (L z (v j))) i):=by
  exact combine ((v.coord i).comp g) (u:=fun z=>L z (v j)) (h j)
 choose q hq hq' using ent
 let T:Matrix ι ι lI2:=Matrix.of q
 have ht (z:K):eval (j4k f z) T.det≠0↔Function.Injective (g.comp (L z)):=
  ajq v T _ _ (fun i j=>hq' i j z)
 refine⟨T.det,lJT T hq,(ht w).mpr ?_,fun z hz x y hxy=>(ht z).mp hz (congrArg g hxy)⟩
 rw[hg]
 exact Function.injective_id
end
section
open Module
theorem column{M R:Type} [AddCommGroup M][Module Generic M][FiniteDimensional Generic M]
  [Fintype R](L:K→(M×Generic) →ₗ[Generic] (R→Generic))
  (h:∀(x:M) i,ajh f 0 1 (fun z=>L z (x,0) i))
  (hy:∀i,ajh f a b (fun z=>L z (0,1) i))
  (w:K)(hi:Function.Injective (L w)):
  ∃q:lI2,Limits a (b+finrank Generic M) (b+finrank Generic M) q ∧
   eval (j4k f w) q≠0∧ ∀z:K,eval (j4k f z) q≠0→Function.Injective (L z):=by
 let v:=(finBasis Generic M).prod (Basis.singleton Unit Generic)
 let A:Fin (finrank Generic M) ⊕ Unit→ℕ:=Sum.elim (fun _=>0) (fun _=>a)
 let B:Fin (finrank Generic M) ⊕ Unit→ℕ:=Sum.elim (fun _=>1) (fun _=>b)
 have hx:∀j i,ajh f (A j) (B j) (fun z=>L z (v j) i):=by
  rintro (j|⟨⟩) i
  · simpa[A,B,v,Basis.prod_apply] using h (finBasis Generic M j) i
  · simpa[A,B,v,Basis.prod_apply] using hy i
 have h₁: ∑i,A i=a:=by simp[A,Fintype.sum_sum_type]
 have h₂: ∑i,B i=b+finrank Generic M:=by simp[B,Fintype.sum_sum_type,add_comm]
 simpa only[h₁,h₂] using minor v A B L hx w hi
theorem ajh.constant(c:Generic):ajh f a b (fun _=>c):=
 ⟨C c,Limits.const _,fun _=>eval_C _⟩
theorem ajh.add{g h:K→Generic}(hg:ajh f a b g)(hh:ajh f a b h):
  ajh f a b (fun z=>g z+h z):=by
 obtain⟨p,hp,he⟩:=hg
 obtain⟨q,hq,he'⟩:=hh
 exact⟨p+q,hp.add hq,fun z=>by rw[map_add,he,he']⟩
end
section
open cfN
variable{P Q R:dNu}{z:K}{J:Finset I}
section
theorem ajh.sum{ι:Type}{t:Finset ι}{g:ι→K→Generic}
  (h:∀i∈t,ajh f a b (g i)):ajh f a b (fun z=> ∑i∈t,g i z):=by
 induction t using Finset.induction_on with
 | empty=>simpa using (ajh.constant (f:=f) (a:=a) (b:=b) 0)
 | @insert i t hi ih=>
  simp only[sum_insert hi]
  exact(h i (mem_insert_self ..)).add (ih (fun j hj=>h j (mem_insert_of_mem hj)))
theorem ajh.mul{g h:K→Generic}(hg:ajh f a b g)(hh:ajh f d e h):
  ajh f (a+d) (b+e) (fun z=>g z*h z):=by
 obtain⟨p,hp,he⟩:=hg
 obtain⟨q,hq,he'⟩:=hh
 exact⟨p*q,hp.mul hq,fun z=>by rw[map_mul,he,he']⟩
theorem ajh.scale{g:K→Generic}(hg:ajh f a b g)(c:Generic):
  ajh f a b (fun z=>g z*c):=hg.mul (ajh.constant (a:=0) (b:=0) c)
theorem ahu(hp:degreeOf 1 P+degreeOf 2 P≤n)(i:ℕ):
  ajh f 0 n (fun z=>((value z P).map baseK).coeff i):=by
 let T:=(aAM P).coeff i
 simp only[Polynomial.coeff_map,dOi]
 conv=>rhs;ext z;rw[show(aAM P).coeff i=T from rfl,T.as_sum,map_sum,map_sum]
 apply ajh.sum
 intro w hw
 have h₀:w 0≤degreeOf 1 P:=(le_degreeOf_of_mem_support 0 hw).trans
  (degreeOf_coeff_finSuccEquiv P 0 i)
 have h₁:w 1≤degreeOf 2 P:=(le_degreeOf_of_mem_support 1 hw).trans
  (degreeOf_coeff_finSuccEquiv P 1 i)
 have hx:Limits 0 1 1 (MvPolynomial.X (some 0):lI2):=
  (Limits.kZr _).mono le_rfl le_rfl Dp
 have hy:Limits 0 1 1 (MvPolynomial.X (some 1):lI2):=Limits.kZr (d:=1) 1
 refine⟨C (baseK (T.coeff w))*(MvPolynomial.X (some 0)^w 0*MvPolynomial.X (some 1)^w 1),
  (((hx.pow _).mul (hy.pow _)).mono (by simp) (by omega) (by omega)).alo _,?_⟩
 intro z
 dsimp only
 rw[point,eval_monomial,Finsupp.prod_fintype _ _ (by simp)]
 simp[Fin.prod_univ_succ,j4k,jet,baseK,a6J.a6M.σ,frobenius_def]
theorem lLo(hp:degreeOf 1 P+degreeOf 2 P≤n)(i:ℕ)(F:Polynomial Generic):
  ajh f 0 n (fun z=>(((value z P).map baseK)*F).coeff i):=by
 simp only[Polynomial.coeff_mul]
 apply ajh.sum
 intro j _
 exact(ahu hp _).scale _
end
section
abbrev center:=toGeneric Polynomial.X
def lLi(i:I):=baseK (P1.node i)
theorem acv{F L:Polynomial Generic}(hd:F.natDegree≤131071)
  (hl:131071<L.natDegree+m+J.card)(hn:L.eval center≠0)
  (hs:∀i∈J,L.eval (lLi i)≠0)(h:L∣F)
  (ht:∀j:Fin m,Polynomial.eval center (Polynomial.hasseDeriv j.val F)=0)
  (hx:∀i∈J,F.eval (lLi i)=0):F=0:=by
 have ha:(Polynomial.X-Polynomial.C center)^m∣F:=by
  rw[←Polynomial.X_pow_dvd_taylor_iff_X_sub_C_pow_dvd,Polynomial.X_pow_dvd_iff]
  intro j hj
  rw[Polynomial.taylor_coeff]
  exact ht ⟨j,hj⟩
 have hb:IsCoprime (Polynomial.X-Polynomial.C center) L:=
  (Polynomial.prime_X_sub_C _).coprime_iff_not_dvd.mpr
   (fun h=>hn (Polynomial.dvd_iff_isRoot.mp h))
 obtain⟨G,rfl⟩:=h
 by_cases hg:G=0
 · rw[hg,mul_zero]
 have hl':L≠0:=fun he=>hn (by rw[he,Polynomial.eval_zero])
 rw[Polynomial.natDegree_mul hl' hg] at hd
 have hdiv:=(hb.pow_left (m:=m)).dvd_of_dvd_mul_left ha
 rw[←Polynomial.X_pow_dvd_taylor_iff_X_sub_C_pow_dvd,Polynomial.X_pow_dvd_iff] at hdiv
 let x: ↥J→Generic:=fun i=>lLi i.val
 have hi:Function.Injective x:=fun _ _ hh=>Subtype.ext (P1.node.injective (baseK.injective hh))
 have hh (i: ↥J):x i≠center:=fun he=>
  Polynomial.X_ne_C (P1.node i.val) (j4w he.symm)
 refine(hg (kZK hi hh (by rw[Fintype.card_coe];omega:
  G.natDegree< m+Fintype.card ↥J) le_rfl ?_ ?_)).elim
 · intro j
   rw[←Polynomial.taylor_coeff];exact hdiv _ j.isLt
 intro i
 have he:=hx i.val i.property
 rw[Polynomial.eval_mul] at he
 exact(mul_eq_zero.mp he).resolve_left (hs _ i.property)
def width(J:Finset I):=max (109971-J.card) 1
theorem independent(hc:Orbit.Clear P Q z)(he:21101≤degreeOf 0 Q)
  {F G:Polynomial Generic}(hd:F.natDegree≤131071)
  (h:(value z P).map baseK*F+(value z Q).map baseK*G=0)
  (ht:∀j:Fin (width J),Polynomial.eval center (Polynomial.hasseDeriv j.val F)=0)
  (hx:∀i∈J,F.eval (lLi i)=0):F=0∧G=0:=by
 have hr:IsCoprime ((value z P).map baseK) ((value z Q).map baseK):=
  hc.rel.map (Polynomial.mapRingHom baseK)
 have hdv:(value z Q).map baseK∣F:=
  hr.symm.dvd_of_dvd_mul_left ((eq_neg_of_add_eq_zero_left h).symm ▸
   dvd_neg.mpr (dvd_mul_right _ _))
 have hn:Polynomial.eval center ((value z Q).map baseK)≠0:=by
  rw[center,baseK,kYz]
  exact(map_ne_zero_iff toGeneric j4w).mpr hc.right.1
 have hs (i:I) (_:i∈J):Polynomial.eval (lLi i) ((value z Q).map baseK)≠0:=by
  rw[lLi,Polynomial.eval_map_apply]
  exact(map_ne_zero_iff _ baseK.injective).mpr (hc.lKX i).2
 have hf:=acv hd (by rw[Polynomial.natDegree_map,hc.right.2];unfold width;omega) hn hs hdv ht hx
 rw[hf,mul_zero,zero_add] at h
 exact⟨hf,(mul_eq_zero.mp h).resolve_left (fun hz=>hn (by rw[hz,Polynomial.eval_zero]))⟩
end
section
abbrev Vector:=Polynomial.degreeLT Generic 131072
abbrev lJa:=Vector×Vector
abbrev g60(J:Finset I) (m:ℕ):=Fin 153809 ⊕ Fin m ⊕ ↥J
abbrev lIY(J:Finset I) (m:ℕ):=g60 J m→Generic
theorem dimension:Module.finrank Generic lJa=262144:=by
 rw[Module.finrank_prod,(Polynomial.degreeLTEquiv Generic 131072).finrank_eq,
  Module.finrank_pi,Fintype.card_fin]
theorem lME(F:Vector):F.val.natDegree≤131071:=by
 by_cases hn:F.val=0
 · simp[hn]
 exact Nat.le_of_lt_succ ((Polynomial.natDegree_lt_iff_degree_lt hn).mpr
  (Polynomial.mem_degreeLT.mp F.property))
def lJg(F:Polynomial K)(hd:F.natDegree≤131071):Vector:=
 ⟨F.map baseK,Polynomial.mem_degreeLT.mpr (by
  apply lt_of_le_of_lt Polynomial.degree_map_le
  by_cases hn:F=0
  · rw[hn,Polynomial.degree_zero];exact WithBot.bot_lt_coe _
  exact(Polynomial.natDegree_lt_iff_degree_lt hn).mp (Nat.lt_succ_of_le hd))⟩
def relation(P Q:dNu)(z:K):lJa →ₗ[Generic] Polynomial Generic:=
 ((LinearMap.mulLeft Generic ((value z P).map baseK)).comp (Polynomial.degreeLT Generic 131072).subtype).coprod
  ((LinearMap.mulLeft Generic ((value z Q).map baseK)).comp (Polynomial.degreeLT Generic 131072).subtype)
theorem lLv(F:lJa):
  relation P Q z F=(value z P).map baseK*F.1.val+(value z Q).map baseK*F.2.val:=rfl
def observe(P Q:dNu)(J:Finset I)(m:ℕ)(z:K):
  lJa →ₗ[Generic] lIY J m:=
 let π:=(Polynomial.degreeLT Generic 131072).subtype.comp (LinearMap.fst Generic Vector Vector)
 LinearMap.pi (fun i=>Sum.elim
  (fun j:Fin 153809=>(Polynomial.lcoeff Generic j.val).comp (relation P Q z))
  (Sum.elim
   (fun j:Fin m=>((Polynomial.leval center).comp (Polynomial.hasseDeriv j.val)).comp π)
   (fun j: ↥J=>(Polynomial.leval (lLi j.val)).comp π)) i)
theorem lK4(h:aAx u f s P Q R)(F:lJa)(i:g60 J m):
  ajh f 0 1 (fun z=>observe P Q J m z F i):=by
 obtain⟨ha,hb,hc,hd,_⟩:=Orbit.affine h
 rcases i with i | i | i
 · exact(lLo (by omega:degreeOf 1 P+degreeOf 2 P≤1) i.val F.1.val).add
    (lLo (by omega:degreeOf 1 Q+degreeOf 2 Q≤1) i.val F.2.val)
 · exact ajh.constant (Polynomial.eval center (Polynomial.hasseDeriv i.val F.1.val))
 · exact ajh.constant (F.1.val.eval (lLi i.val))
end
section
theorem lLw(h:aAx u f s P Q R)(F:lJa):
  (relation P Q z F).natDegree≤153808:=by
 have he:=Cut.lL2 h
 unfold dOk at he
 have hp:=(dOj z P).trans ((le_max_left ..).trans he)
 have hq:=(dOj z Q).trans ((le_max_right ..).trans he)
 rw[lLv]
 refine(Polynomial.natDegree_add_le ..).trans (max_le (Polynomial.natDegree_mul_le.trans ?_)
  (Polynomial.natDegree_mul_le.trans ?_))<;>rw[Polynomial.natDegree_map] <;>
  have:=lME F.1<;>have:=lME F.2<;>omega
theorem lK5(h:aAx u f s P Q R)(hc:Orbit.Clear P Q z)
  (he:21101≤degreeOf 0 Q):
  Function.Injective (observe P Q J (width J) z):=by
 apply LinearMap.ker_eq_bot.mp
 apply LinearMap.ker_eq_bot'.mpr
 intro F hF
 have h₀:relation P Q z F=0:=by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro n
  change (relation P Q z F).coeff n=(0:Polynomial Generic).coeff n
  rw[Polynomial.coeff_zero]
  by_cases hn:n<153809
  · exact congrFun hF (.inl ⟨n,hn⟩)
  exact Polynomial.coeff_eq_zero_of_natDegree_lt ((lLw h F).trans_lt (by omega))
 rw[lLv] at h₀
 obtain⟨ha,hb⟩:=independent (J:=J) hc he (lME F.1) h₀
  (fun j=>congrFun hF (.inr (.inl j))) (fun i hi=>congrFun hF (.inr (.inr ⟨i,hi⟩)))
 exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
def a9j(h:aAx u f s P Q R)(hz:z∈s):lJa:=
 ⟨lJg (f z) (a6J.dN3 h.family z hz),
  lJg (a6J.a6M.dN5 f z) (Polynomial.natDegree_map_le.trans
   (a6J.dN3 h.family z hz))⟩
theorem lJd(h:aAx u f s P Q R)(hz:z∈s):
  relation P Q z (a9j h hz)=(value z R).map baseK:=by
 rw[←h.law z hz,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul]
 rfl
theorem lJc(h:aAx u f s P Q R)(hz:z∈s)(j:ℕ):
  Polynomial.eval center (Polynomial.hasseDeriv j (a9j h hz).1.val) =
   toGeneric (Polynomial.hasseDeriv j (f z)):=by
 change Polynomial.eval center (Polynomial.hasseDeriv j ((f z).map baseK))=_
 rw[Polynomial.hasseDeriv_map,center,baseK,kYz]
end
section
variable{U ι:Type} [AddCommGroup U][Module Generic U]
def adjoin(T:U →ₗ[Generic] (ι→Generic))(b:ι→Generic)
  (g:U →ₗ[Generic] Generic)(c:Generic):
  U×Generic →ₗ[Generic] (Option ι→Generic):=
 let A:=T.coprod ((LinearMap.id (R:=Generic) (M:=Generic)).smulRight b)
 let C':=g.coprod ((LinearMap.id (R:=Generic) (M:=Generic)).smulRight c)
 LinearMap.pi fun i=>Option.elim i C' (fun j=>(LinearMap.proj j).comp A)
theorem lJf{T:U →ₗ[Generic] (ι→Generic)}{b:ι→Generic}
  {g:U →ₗ[Generic] Generic}{c:Generic}{v:U}(ht:Function.Injective T)
  (hb:T v=b):
  Function.Injective (adjoin T b g c)↔g v≠c:=by
 subst b
 rw[←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
 constructor
 · intro hn he
   have hz:adjoin T (T v) g c (-v,1)=0:=by
    funext i
    cases i<;>simp[adjoin,he]
   exact one_ne_zero (congrArg Prod.snd (hn _ hz))
 rintro h ⟨x,y⟩ hx
 have hh:T (x+y•v)=T 0:=by
  rw[map_add,map_smul,map_zero]
  exact funext (fun j=>congrFun hx (some j))
 have hg:g x+y*c=0:=congrFun hx none
 have he:g x+y*g v=0:=by
  rw[←smul_eq_mul,←map_smul,←map_add,ht hh,map_zero]
 have hz:y=0:=(mul_eq_zero.mp (show y*(g v-c)=0 by
  rw[mul_sub];linear_combination he-hg)).resolve_right (sub_ne_zero.mpr h)
 subst y
 simpa using (show(x,(0:Generic))=(0,0) from Prod.ext (by simpa using ht hh) rfl)
theorem lJJ[Fintype ι][FiniteDimensional Generic U]
  (T:K→U →ₗ[Generic] (ι→Generic))(B:K→ι→Generic)
  (g:U →ₗ[Generic] Generic)(C':K→Generic)
  (hc:∀v i,ajh f 0 1 (fun z=>T z v i))
  (hb:∀i,ajh f a b (fun z=>B z i))(hd:ajh f a b C')
  {w:K}(hi:Function.Injective (adjoin (T w) (B w) g (C' w))):
  ∃q:lI2,Limits a (b+Module.finrank Generic U) (b+Module.finrank Generic U) q ∧
   eval (j4k f w) q≠0 ∧
    ∀z,eval (j4k f z) q≠0→Function.Injective (adjoin (T z) (B z) g (C' z)):=by
 refine column (fun z=>adjoin (T z) (B z) g (C' z)) ?_ ?_ w hi
 · rintro v (_|i)
   · simpa[adjoin] using (ajh.constant (f:=f) (a:=0) (b:=1) (g v))
   · simpa[adjoin] using hc v i
 · rintro (_|i)
   · simpa[adjoin] using hd
   · simpa[adjoin] using hb i
end
end
end Recover
end abk.a5m.lI3
end
end
end
end GroupLegacyPart129
section GroupLegacyPart130
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
set_option maxHeartbeats 900000
section
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.lI3
open Geometry PolynomialDifferential MvPolynomial Finset
open ProximityPrize.Benchmark abk.Protocol
open scoped Polynomial Classical
variable{u:dNw}{f:a5j}{s:Finset K}{b a j:ℕ}
variable{H B:ℕ}
namespace Recover
variable{m n d e ℓ:ℕ}
open cfN
variable{P Q R:dNu}{z:K}{J:Finset I}
variable{V:j4g f s H B ℓ}{p:Series}{t:I}
section
def site(t:I):lJa →ₗ[Generic] Generic:=
 (Polynomial.leval (lLi t)).comp
  ((Polynomial.degreeLT Generic 131072).subtype.comp (LinearMap.fst Generic Vector Vector))
def expect(f:a5j)(p:Series)(u:dNw)(m:ℕ)(t:I)(z:K):=
 factor p f z^m*baseK (u 0 t+z*u 1 t)
def rhs(h:Regular V p)(u:dNw)(R:dNu)(J:Finset I)(m:ℕ)(z:K):
  lIY J m:=
 Sum.elim
  (fun i=>factor p f z^m*((value z R).map baseK).coeff i.val)
  (Sum.elim (fun j=>eval (j4k f z) (reader h m j.val))
   (fun i=>expect f p u m i.val z))
abbrev Pay(f:a5j) (H B m:ℕ) (d:K→Generic):=
 ajh f (m*(2*H)+1) (m*(2*B)+2) d
theorem lJ7(h:Regular V p)(u:dNw)(m:ℕ)(t:I):
  Pay f H B m (expect f p u m t):=
 ⟨target u p m t,(lMa h m u t).mono le_rfl (by omega) (by omega),
  fun z=>lL9 p m u t z f⟩
theorem lLy{S:Finset K}(h:Regular V p)(hu:aAx u f S P Q R)(i:g60 J m):
  Pay f H B m (fun z=>rhs h u R J m z i):=by
 rcases i with i | i | i
 · obtain⟨_,_,_,_,ha,hb⟩:=Orbit.affine hu
   have hg:ajh f (m*(2*H)+1) (m*(2*B)) (fun z=>factor p f z^m):=
    ⟨gate p^m,((j4s h).pow m).mono (by omega) le_rfl le_rfl,fun _=>map_pow ..⟩
   exact hg.mul (ahu (P:=R) (n:=2) (by omega) i.val)
 · exact⟨reader h m i.val,(j4F h i.isLt.le).mono le_rfl (by omega) (by omega),fun _=>rfl⟩
 · exact lJ7 h u m i.val
end
section
variable{S:Finset K}
section
structure lI9(u:dNw) (f:a5j) (S s:Finset K) (P Q R:dNu):Prop where
 law:aAx u f S P Q R
 sub:s⊆S
 ok:∀z∈s,Orbit.Clear P Q z
 high:21101≤degreeOf 0 Q
def depth(V:j4g f s H B ℓ)(p:Series)(u:dNw):=width (lLS V p u)
theorem lKS(h:Regular V p)(hs:lI9 u f S s P Q R)(hz:z∈V.aaR):
  observe P Q (lLS V p u) (depth V p u) z
   (factor p f z^depth V p u•a9j hs.law (hs.sub (V.sub hz))) =
   rhs h u R (lLS V p u) (depth V p u) z:=by
 let J:=lLS V p u
 let m:=depth V p u
 have hm:m<2130706433:=by unfold m depth width;omega
 have hm':m≠0:=by unfold m depth width;omega
 have hx:=hs.sub (V.sub hz)
 rw[map_smul]
 funext i
 rw[Pi.smul_apply,smul_eq_mul]
 rcases i with i | i | i
 · change factor p f z^m*(relation P Q z (a9j hs.law hx)).coeff i.val =
    factor p f z^m*((value z R).map baseK).coeff i.val
   rw[lJd]
 · change factor p f z^m*Polynomial.eval center
     (Polynomial.hasseDeriv i.val (a9j hs.law hx).1.val) =
    eval (j4k f z) (reader h m i.val)
   rw[lJc,j4E h i.isLt.le hm hz]
 · change factor p f z^m*Polynomial.eval (baseK (P1.node i.val)) ((f z).map baseK) =
    expect f p u m i.val z
   rw[expect,Polynomial.eval_map_apply]
   by_cases hn:factor p f z=0
   · rw[hn,zero_pow hm',zero_mul,zero_mul]
   have ha:z∈V.akE (gate p):=mem_filter.mpr ⟨hz,hn⟩
   have hi:err u f z i.val=0:=(mem_filter.mp i.property).2 z ha
   rw[sub_eq_zero.mp hi]
def lEl(h:Regular V p)(u:dNw)(P Q R:dNu)(t:I)(z:K):=
 adjoin (observe P Q (lLS V p u) (depth V p u) z)
  (rhs h u R (lLS V p u) (depth V p u) z) (site t) (expect f p u (depth V p u) t z)
theorem lMe(h:Regular V p)(hs:lI9 u f S s P Q R)(hz:z∈V.aaR):
  Function.Injective (lEl h u P Q R t z)↔
   z∈V.akE (gate p)∧err u f z t≠0:=by
 erw [lEl,lJf (lK5 hs.law (hs.ok z (V.sub hz)) hs.high) (lKS h hs hz)]
 let m:=depth V p u
 have hm:m≠0:=by unfold m depth width;omega
 rw[map_smul,smul_eq_mul]
 change factor p f z^m*Polynomial.eval (baseK (P1.node t)) ((f z).map baseK) ≠
  expect f p u m t z↔_
 rw[expect,Polynomial.eval_map_apply,←sub_ne_zero,←mul_sub,←map_sub,mul_ne_zero_iff,
  map_ne_zero_iff _ baseK.injective]
 unfold err
 rw[show factor p f z^m≠0↔factor p f z≠0 from
  ⟨fun hh he=>hh (by rw[he,zero_pow hm]),fun hh=>pow_ne_zero _ hh⟩]
 simp only[aAv.akE,mem_filter,hz,true_and,factor]
end
section
theorem test(h:Regular V p)(hs:lI9 u f S s P Q R)(t:I)
  (ht:t∉lLS V p u):
  ∃q:lI2,Limits (depth V p u*(2*H)+1) (depth V p u*(2*B)+262146)
   (depth V p u*(2*B)+262146) q ∧
   q∉V.aPx∧ ∀z∈V.aaR,t∈zeros u f z→eval (j4k f z) q=0:=by
 have hw:∃w∈V.akE (gate p),err u f w t≠0:=by
  by_contra! hn
  exact ht (mem_filter.mpr ⟨mem_univ _,hn⟩)
 obtain⟨w,hw,he⟩:=hw
 have hw':=(mem_filter.mp hw).1
 have hi:=(lMe (t:=t) h hs hw').mpr ⟨hw,he⟩
 let J:=lLS V p u
 let m:=depth V p u
 obtain⟨q,hq,hn,hv⟩:=lJJ (observe P Q J m) (rhs h u R J m) (site t) (expect f p u m t)
  (lK4 hs.law) (lLy h hs.law) (lJ7 h u m t) (w:=w) hi
 rw[dimension,add_assoc,show 2+262144=262146 by rfl] at hq
 refine⟨q,hq,fun hh=>hn (V.on hh hw'),fun z hz h₁=> ?_⟩
 by_contra hne
 exact((lMe h hs hz).mp (hv z hne)).2 (mem_filter.mp h₁).2
def meter'(m:ℕ):=(2*m+1748)*(16*150)
theorem proper{V:j4g f s 16 150 ℓ}(h:Regular V p)(hs:lI9 u f S s P Q R)
  (t:I)(ht:t∉lLS V p u):
  ∃q:lI5,q.totalDegree≤ meter' (depth V p u)∧q∉V.P ∧
   ∀z∈V.aaR, ∀x:At,project (weights 16 150) V.c x=j4k f z →
    t∈zeros u f z→eval (j4G group x) q=0:=by
 obtain⟨q,hq,hn,hv⟩:=test h hs t ht
 obtain⟨L,hL,he⟩:=j4x (H:=16) (B:=150) (e:=meter' (depth V p u)) hq
  (by unfold meter';omega) (by unfold meter';omega) V.c
 refine⟨L,hL,?_,fun z hz x hx hi=> ?_⟩
 · intro h'
   apply hn
   have hm:=V.dense.j4t V.one_lt V.aaS L
   rw[he] at hm
   change j4y group (pull (weights 16 150) V.c q)∈V.P
   simpa only[sub_sub_cancel] using V.P.sub_mem h' hm
 rw[k0j,he,kYS,hx,hv z hz hi]
end
section
abbrev aav:=329997
theorem lKq(c:ℕ)(hc:c<131072):
  (262144-c)*meter' (max (109971-c) 1)<limit 16 150 aav*(A-c):=by
 have hh:(262144-c)*(2*max (109971-c) 1+1748)<330000*(A-c):=by
  unfold A
  by_cases he:c<109971
  · rw[max_eq_left (by omega:1≤109971-c)]
    have h₁:c≤262144:=by omega
    have h₂:c≤176547:=by omega
    zify [h₁,h₂,he.le]
    nlinarith [mul_nonneg (Int.natCast_nonneg c) (show 0≤109971-(c:ℤ) by omega)]
  rw[max_eq_right (by omega:109971-c≤1)]
  omega
 rw[show limit 16 150 aav=330000*(16*150) by decide,meter',←mul_assoc,mul_right_comm 330000]
 exact Nat.mul_lt_mul_of_pos_right hh Dp
theorem lK6(V:j4g f s H B ℓ){d:ℕ}{J:Finset I}{Q:I→lI5}
  (hm:∀z∈s,d≤(zeros u f z).card)
  (hv:∀t∉J, ∀z∈V.aaR, ∀x:At,project (weights H B) V.c x=j4k f z →
    t∈zeros u f z→eval (j4G group x) (Q t)=0):
  ∀y∈V.sample, ∏t∈univ \ J,Q t∈afE y (d-J.card):=by
 intro y hy
 obtain⟨z,hz,x,rfl,he⟩:=V.labelled y hy
 exact adO (hm z (V.sub hz)) (fun t ht=>hv t ht z hz x he)
theorem ab6(V:j4g f s H B ℓ){d:ℕ}{J:Finset I}{Q:I→lI5}
  (hm:∀z∈s,d≤(zeros u f z).card)
  (ht:0<d-J.card)
  (hc:(∏t∈univ \ J,Q t).totalDegree<limit H B ℓ*(d-J.card))
  (hn:∀t∉J,Q t∉V.P)
  (hv:∀t∉J, ∀z∈V.aaR, ∀x:At,project (weights H B) V.c x=j4k f z →
    t∈zeros u f z→eval (j4G group x) (Q t)=0):False:=by
 have hsites:=lK6 (u:=u) (d:=d) (J:=J) (Q:=Q) V hm hv
 have he: ∏t∈univ \ J,Q t∈V.P:=
  V.dense.avw V.j4B ht hsites (by exact_mod_cast hc)
 have:=V.dense.prime
 obtain⟨t,ht,hh⟩:=Ideal.IsPrime.prod_mem_iff.mp he
 exact hn t (mem_sdiff.mp ht).2 hh
theorem j4q{V:j4g f s 16 150 aav}(h:Regular V p)
  (hs:lI9 u f S s P Q R):False:=by
 let J:=lLS V p u
 have hu:=hs.law.family.sub hs.sub
 have hc:J.card<131072:=lLT h hu
 choose! q hq hn hv using proper h hs
 have ht:0<A-J.card:=by unfold A;omega
 refine ab6 (u:=u) (Q:=q) V hu.mass ht ?_ hn hv
 refine(totalDegree_finsetProd _ _).trans_lt ?_
 refine(sum_le_sum fun t ht=>hq t (mem_sdiff.mp ht).2).trans_lt ?_
 rw[sum_const,smul_eq_mul,card_sdiff_of_subset (subset_univ _),card_univ,IRSProfile.card_index]
 exact lKq J.card hc
end
end
section
variable{S T:Finset K}
theorem lI9.restrict(hs:lI9 u f S s P Q R)(ht:T⊆s):
  lI9 u f S T P Q R:=
 ⟨hs.law,Subset.trans ht hs.sub,fun z hz=>hs.ok z (ht hz),hs.high⟩
theorem count(hs:lI9 u f S s P Q R){q:Series}(hn:q≠0)
  (hp:Limits 16 150 150 q)(hz:∀z∈s,eval (jet f z) q=0)
  (hv:ajR f s q):s.card≤charge 16 150 aav:=by
 by_contra! hl
 have h:abn 16 150:=⟨by decide,by decide,by decide⟩
 have hne:gen q≠0:=(map_ne_zero_iff _ (MvPolynomial.map_injective _ j4w)).mpr hn
 have he (z:K) (hh:z∈s):eval (j4k f z) (gen q)=0:=by
  rw[j4P,hz z hh,map_zero]
 obtain⟨V⟩:=h.choose hl hne (hp.auA toGeneric) he
 obtain⟨p,hh⟩:=V.regular hp hz hv
 exact j4q hh hs
theorem bound(hs:lI9 u f S s P Q R){q:Series}
  (hn:q≠0)(hp:Limits 16 150 150 q)(hz:∀z∈s,eval (jet f z) q=0):
  s.card≤charge 16 150 aav+(16+150)*2130706434:=by
 have h:abn 16 150:=⟨by decide,by decide,by decide⟩
 have he:gen q≠0:=(map_ne_zero_iff _ (MvPolynomial.map_injective _ j4w)).mpr hn
 obtain⟨n,hr,hd,ha⟩:=lJH he (hp.auA toGeneric).total h.sum
 let r:=gen ((pderiv none)^[n] q)
 let t:=s.filter fun z=>eval (j4k f z) r=0
 have ht:t.card≤(16+150)*2130706434:=by
  refine le_trans ?_ ((lJB r).trans (Nat.mul_le_mul_right _ hd))
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
   (lJC ha (hd.trans_lt h.sum) hr) baseK.injective.injOn
  intro z hz'
  rw[lJA ha f]
  exact(mem_filter.mp hz').2
 have vis:ajR f (s \ t) q:=by
  intro z hs
  refine⟨n,fun h₁=>(mem_sdiff.mp hs).2 (mem_filter.mpr ⟨(mem_sdiff.mp hs).1,?_⟩)⟩
  unfold r
  rw[j4P,h₁,map_zero]
 have hsub:s \ t⊆s:=sdiff_subset
 have hv:=count (hs.restrict hsub) hn hp (fun z ht'=>hz z (hsub ht')) vis
 have hl:=le_card_sdiff t s
 omega
theorem stop(h:aAx u f s P Q R)(he:21101≤dOk P Q){q:Series}
  (hn:q≠0)(hp:Limits 16 150 150 q)(hz:∀z∈s,eval (jet f z) q=0):False:=by
 obtain⟨t,ha,ht,hc⟩:=Orbit.clear h
 rw[dOk,Orbit.aCc h,max_self] at he
 have hs:lI9 u f s t P Q R:=⟨h,ha,hc,he⟩
 have hb:=bound hs hn hp (fun z hh=>hz z (ha hh))
 exact(not_lt_of_ge (ht.trans hb)) (by decide+kernel)
end
end Recover
end abk.a5m.lI3
end
end
section
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Cut.lI1
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{u:dNw}{f:a5j}{s:Finset K}
variable{a b d m n B H r:ℕ}
open cfN
variable{P Q R:dNu}{F G L:ahI}{i:I}
open lI3 (Series ajz jet)
open a6J.a6M (p σ dN5)
variable{z:K}{e:lI4}
section
theorem lL1(h:degreeOf 1 P+degreeOf 2 P≤n):abo dGM n P:=by
 intro e he
 rw[fy9]
 exact(Nat.add_le_add (le_degreeOf_of_mem_support 1 he) (le_degreeOf_of_mem_support 2 he)).trans h
theorem lKs(h:aAx u f s P Q R):
  weightedTotalDegree joint (row P Q R)≤2:=by
 obtain⟨ha,hb,hc,hd,he,hf⟩:=Orbit.affine h
 apply lHF.mp
 have hp:=lMx (lL1 (by omega:degreeOf 1 P+degreeOf 2 P≤1))
 have hq:=lMx (lL1 (by omega:degreeOf 1 Q+degreeOf 2 Q≤1))
 exact((hp.mul (abo.var 3)).add (hq.mul (abo.var 4))).sub
  (lMx (lL1 (by omega:degreeOf 1 R+degreeOf 2 R≤2)))
def aid:ℕ:=12*176547
def budget(r:ℕ):=166-16*r
def left(r:ℕ):=volume 131071 aid 16 (budget r)
def bg4(r:ℕ):=volume 131071 (aid-(131071+21101)) 15 (budget r-r)
def lwM(r:ℕ):=volume 1 12 11 (budget r)
def lKz(r:ℕ):=volume 1 11 10 (budget r-r)
theorem aas(lo:1≤r)(hi:r≤2):
  262144*lwM r+bg4 r<left r+262144*lKz r:=by
 interval_cases r<;>decide+kernel
theorem lKO(hw:21101≤dOk P Q):
  131071+21101≤weightedTotalDegree (height 131071) (row P Q R):=by
 let h:=weightedTotalDegree (height 131071) (row P Q R)
 have hc:abo (height 131071) h (row P Q R):=lHF.mpr le_rfl
 have ha:=lKM (hc.pd 3)
 have hb:=lKM (hc.pd 4)
 rw[lLG,down_up] at ha
 rw[lLF,down_up] at hb
 have hl:21101≤h-131071:=hw.trans (max_le ha hb)
 change _≤h
 omega
abbrev Source(r:ℕ):=box 131071 aid 16 (budget r)
abbrev lI0(r:ℕ):=box 131071 (aid-(131071+21101)) 15 (budget r-r)
abbrev lI8(r:ℕ):=box 1 11 10 (budget r-r)
theorem divide(h:Reduced P Q R)(hl:21101≤dOk P Q)
  (hr:weightedTotalDegree joint (row P Q R)=r)
  (hf:F∈Source r)(he:F=row P Q R*G):G∈lI0 r:=by
 by_cases hg:G=0
 · rw[hg];exact Submodule.zero_mem _
 have hn:=lLB h.lp Q R
 obtain⟨ha,hb,hc⟩:=(aF8 (by decide:0<aid)).mp hf
 have h₁:=lHF.mp ha
 have h₂:=lHF.mp hb
 have h₃:=lHF.mp hc
 rw[he,lHG hn hg] at h₁ h₂ h₃
 rw[lLE h.lp] at h₂
 rw[hr] at h₃
 have hm:=lKO (R:=R) hl
 apply(aF8 (by decide:0<aid-(131071+21101))).mpr
 exact⟨lHF.mpr (by omega),lHF.mpr (by omega),lHF.mpr (by omega)⟩
def multiples(L:ahI)(r:ℕ): ↥(lI0 r) →ₗ[K] ahI where
 toFun x:=L*x.val
 map_add' _ _:=mul_add _ _ _
 map_smul' _ _:=mul_smul_comm _ _ _
theorem select{M N:Type} [AddCommGroup M][Module K M][Module.Finite K M]
  [AddCommGroup N][Module K N][Module.Finite K N]
  (g:M →ₗ[K] N)(t:M →ₗ[K] ahI)
  (hi:∀x∈LinearMap.ker g,t x=0→x=0)
  (hl:finrank K N+finrank K (lI0 r)<finrank K M)(L:ahI):
  ∃x∈LinearMap.ker g,t x∉LinearMap.range (multiples L r):=by
 by_contra! hn
 let φ:=t.comp (LinearMap.ker g).subtype
 have hh:Function.Injective φ:=by
  intro a b he
  exact Subtype.ext (sub_eq_zero.mp (hi (a.val-b.val)
   (Submodule.sub_mem _ a.property b.property) ((map_sub ..).trans (sub_eq_zero.mpr he))))
 have hx:LinearMap.range φ≤LinearMap.range (multiples L r):=by
  rintro _ ⟨x,rfl⟩
  exact hn _ x.property
 have hker:=(LinearMap.finrank_range_of_inj hh).symm.le.trans
  ((Submodule.finrank_mono hx).trans (LinearMap.finrank_range_le _))
 have hdim:=g.finrank_range_add_finrank_ker
 have hi':=(LinearMap.range g).finrank_le
 omega
end
section
theorem lKB(h:Reduced P Q R)
  (hg:G∈box 1 11 10 H)
  (hd:depth (height 1) 12 (center u i (row P Q R)*G)):G=0:=by
 obtain⟨e,he,hw⟩:=lDO (u:=u) (i:=i) h
 have ho:=lHQ (m:=11) he hw hd
 by_contra hn
 obtain⟨x,hx⟩:=support_nonempty.mpr hn
 have hl:=ho x hx
 rw[ht] at hl
 exact(not_lt_of_ge hl) (((mem_restrictSupport_iff K).mp hg hx).1)
abbrev lIZ(r:ℕ):= ↥(Source r)×(I→ ↥(lI8 r))
abbrev kCn(r:ℕ):= ↥(slots 1 12 11 (budget r))→K
abbrev lI7(r:ℕ):=I→kCn r
theorem lKx(r:ℕ):finrank K (kCn r)=lwM r:=by
 rw[finrank_pi]
 exact(finrank_eq_card_basis (basisRestrictSupport K (slots 1 12 11 (budget r)))).symm.trans
  (size 1 12 11 _)
theorem agE(hl:1≤r)(hr:r≤2):
  finrank K (lI7 r)+finrank K (lI0 r)<finrank K (lIZ r):=by
 have many (M:Type) [AddCommGroup M] [Module K M] [Module.Finite K M]:
   finrank K (I→M)=262144*finrank K M:=by
  rw[finrank_pi_fintype,sum_const,smul_eq_mul,card_univ,IRSProfile.card_index]
 rw[finrank_prod,many (kCn r),many ↥(lI8 r)]
 simp only[lKx,lI0,lI8,Source,size]
 exact aas hl hr
def lJP(u:dNw)(L:ahI)(r:ℕ)(i:I):lIZ r →ₗ[K] ahI where
 toFun x:=center u i x.1.val-center u i L*(x.2 i).val
 map_add' x y:=by simp[mul_add];abel
 map_smul' c x:=by simp[lJr,smul_sub]
def coefficients(r:ℕ):ahI →ₗ[K] kCn r where
 toFun F e:=F.coeff e.val
 map_add' F G:=by funext e;exact map_add (coeffAddMonoidHom e.val) F G
 map_smul' c F:=by funext e;exact coeff_smul _ _ _
def avw(u:dNw)(L:ahI)(r:ℕ):lIZ r →ₗ[K] lI7 r:=
 LinearMap.pi fun i=>(coefficients r).comp (lJP u L r i)
def lKj(r:ℕ):lIZ r →ₗ[K] ahI:=
 (Source r).subtype.comp (LinearMap.fst _ _ _)
theorem lKA(hr:weightedTotalDegree joint L=r)(hle:r≤2)
  {x:lIZ r}(hx:x∈LinearMap.ker (avw u L r))(i:I):
  depth (height 1) 12 (lJP u L r i x):=by
 have h:r≤budget r:=by unfold budget;omega
 have htot:∀e∈(lJP u L r i x).support,Finsupp.weight joint e≤budget r:=by
  have hf:=((aF8 (by decide:0<aid)).mp x.1.property).2.2
  have hg:=((aF8 (by decide:0<11)).mp (x.2 i).property).2.2
  have hc:abo joint r L:=lHF.mpr hr.le
  exact(lJp hf u i).sub (((lJp hc u i).mul hg).mono (by omega))
 intro e he
 by_contra! hn'
 rw[ht,one_mul] at hn'
 have hh:=htot e he
 rw[both] at hh
 have hs:e∈slots 1 12 11 (budget r):=⟨by omega,by omega,hh⟩
 have hz:=LinearMap.mem_ker.mp hx
 exact MvPolynomial.mem_support_iff.mp he (congrFun (congrFun hz i) ⟨e,hs⟩)
def lLx(u:dNw)(L F:ahI):= ∀i:I, ∃G:ahI,
 depth (height 1) 12 (center u i F-center u i L*G)
theorem lMv(h:aAx u f s P Q R)(hr:weightedTotalDegree joint (row P Q R)=r)
  (x:lIZ r)(hx:x∈LinearMap.ker (avw u (row P Q R) r))
  (hz:lKj r x=0):x=0:=by
 have h₀:x.1.val=0:=hz
 refine Prod.ext (Subtype.ext h₀) (funext fun i=>Subtype.ext ?_)
 have hd:=lKA hr (hr ▸ lKs h) hx i
 change depth _ _ (center u i x.1.val-_*(x.2 i).val) at hd
 rw[h₀,map_zero,zero_sub] at hd
 exact lKB (u:=u) (i:=i) h.red (x.2 i).property
  (fun e he=>hd e (by rwa[support_neg]))
theorem interpolate(h:aAx u f s P Q R)(hl:21101≤dOk P Q):
  ∃F∈Source (weightedTotalDegree joint (row P Q R)),
   ¬ (row P Q R∣F)∧lLx u (row P Q R) F:=by
 let r:=weightedTotalDegree joint (row P Q R)
 have hp:=lKu h.red.lp Q R
 have hh:=lKs h
 obtain⟨x,hx,hn⟩:=select (avw u (row P Q R) r) (lKj r)
  (lMv h rfl) (agE hp hh) (row P Q R)
 refine⟨x.1.val,x.1.property,?_,fun i=>⟨(x.2 i).val,lKA rfl hh hx i⟩⟩
 rintro ⟨G,he⟩
 exact hn ⟨⟨G,divide h.red hl rfl x.1.property he⟩,he.symm⟩
end
section
def lJs(P Q R:dNu)(e:lI4)(a:K):Series:=
 lL3 e a*(pack Q^(16-e 4)*top P R^e 4)
def bhD(P Q R:dNu)(F:ahI):Series:=
 ∑e∈F.support,lJs P Q R e (F.coeff e)
theorem lMd(h:abo joint r (row P Q R))(a:K)
  (he:e 3+e 4≤16)(hj:e 1+e 2+(e 3+e 4)≤budget r)(hr:r≤2)(hl:1≤r):
  Limits 16 150 150 (lJs P Q R e a):=by
 have hq:=lK9 (lLz h).2.1
 have ad3:=(lL4 e a).mul ((hq.pow (16-e 4)).mul ((lMm h).pow (e 4)))
 have hh:(16-e 4)*(r-1)+e 4*r=16*(r-1)+e 4:=by
  have h₀:e 4*r=e 4*(r-1)+e 4:=by
   conv_lhs=>rhs;rw[←Nat.sub_add_cancel hl]
   simp[mul_add]
  rw[h₀,←add_assoc,←add_mul,Nat.sub_add_cancel (by omega)]
 unfold budget at hj
 exact ad3.mono (by simp;omega) (by omega) (by omega)
theorem lJG(P Q R:dNu)(a:K)(he:e 4≤16):
  row P Q R∣up Q^16*monomial e a-embed (lJs P Q R e a):=by
 rw[lL5,lJs,map_mul,map_mul,map_pow,map_pow,lJ2]
 have hrow:row P Q R=up Q*MvPolynomial.X 4-embed (top P R):=by
  rw[row,lMn];ring
 have hq:up Q^16=up Q^(16-e 4)*up Q^e 4:=by
  rw[←pow_add,Nat.sub_add_cancel he]
 have heq:up Q^16*(embed (lL3 e a)*MvPolynomial.X 4^e 4) -
   embed (lL3 e a)*(up Q^(16-e 4)*embed (top P R)^e 4) =
   embed (lL3 e a)*up Q^(16-e 4)*((up Q*MvPolynomial.X 4)^e 4-embed (top P R)^e 4):=by
  rw[mul_pow,hq];ring
 rw[heq,hrow]
 exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow ..) _
theorem lJF(P Q R:dNu)(h:abo values 16 F):
  row P Q R∣up Q^16*F-embed (bhD P Q R F):=by
 conv_rhs=>lhs;rhs;rw[F.as_sum]
 rw[mul_sum,bhD,map_sum,←sum_sub_distrib]
 apply dvd_sum
 intro e he
 have hv:=h e he
 rw[lMA] at hv
 exact lJG _ _ _ _ (by omega)
theorem lJt(h:Reduced P Q R)(hc:abo values 16 F)
  (hn:¬row P Q R∣F):bhD P Q R F≠0:=by
 intro he
 have hd:=lJF P Q R hc
 rw[he,map_zero,sub_zero] at hd
 have hp:=lLD h
 rcases hp.dvd_or_dvd hd with hq|hf
 · exact lLC h (lMy h.lq) (lMz Q) (hp.dvd_of_dvd_pow hq)
 exact hn hf
theorem lJu(h:aAx u f s P Q R)(hz:z∈s)(hc:abo values 16 F)
  (he:run f z F=0):eval (jet f z) (bhD P Q R F)=0:=by
 have hd:=map_dvd (run f z) (lJF P Q R hc)
 rw[lLK h hz,zero_dvd_iff,map_sub,map_mul,he,mul_zero,zero_sub,neg_eq_zero,lLJ] at hd
 exact hd
theorem impossible(h:aAx u f s P Q R)(he:21101≤dOk P Q)(hn:¬row P Q R∣F)
  (hf:F∈box 131071 aid 16 (budget (weightedTotalDegree joint (row P Q R))))
  (hv:∀z∈s,run f z F=0):False:=by
 have hs:=(mem_restrictSupport_iff K).mp hf
 have hc:abo values 16 F:=by
  intro e he;rw[lMA];exact(hs he).2.1
 refine lI3.Recover.stop h he (lJt h.red hc hn) ?_
  (fun z hz=>lJu h hz hc (hv z hz))
 unfold bhD
 apply Limits.sum
 intro e he
 exact lMd (lHF.mpr le_rfl) _ (hs he).2.1 (hs he).2.2 (lKs h) (lKu h.red.lp Q R)
end
end abk.a5m.Cut.lI1
end
end
end
end GroupLegacyPart130
section GroupLegacyPart131
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
section
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Cut.lI1
open Geometry MvPolynomial Finset Module ProximityPrize.Benchmark abk.Protocol
open scoped Classical
variable{u:dNw}{f:a5j}{s:Finset K}
variable{a b d m n B H r:ℕ}
open cfN
variable{P Q R:dNu}{F G L:ahI}{i:I}
open lI3 (Series ajz jet)
open a6J.a6M (p σ dN5)
variable{z:K}{e:lI4}
theorem auB{F:ahI}(hi:i∈zeros u f z)(hd:depth (height 1) 12 F):
  van i^12∣place u f z i F:=by
 obtain⟨hy,hw⟩:=lJi hi
 rw[F.as_sum,map_sum]
 apply dvd_sum
 intro e he
 have hb:=hd e he
 rw[ht,one_mul] at hb
 refine(pow_dvd_pow (van i) hb).trans ?_
 rw[pow_add,pow_add,term]
 simp only[place,map_mul,map_pow,eval₂Hom_C,eval₂Hom_X']
 exact dvd_mul_of_dvd_right (mul_dvd_mul dvd_rfl (dvd_mul_of_dvd_right
  (dvd_mul_of_dvd_right (mul_dvd_mul (pow_dvd_pow_of_dvd hy _) (pow_dvd_pow_of_dvd hw _)) _) _)) _
theorem repeated(hi:i∈zeros u f z)(hl:run f z L=0)(ht:lLx u L F):
  van i^12∣run f z F:=by
 obtain⟨G,hg⟩:=ht i
 have hh:=auB hi hg
 rw[map_sub,map_mul,lLh,lLh,hl,zero_mul,sub_zero] at hh
 exact hh
theorem lLI(hf:(f z).natDegree≤131071)(hs:F∈Source r):
  (run f z F).natDegree<aid:=by
 rw[F.as_sum,map_sum]
 apply lt_of_le_of_lt _ (show aid-1<aid by decide+kernel)
 apply Polynomial.natDegree_sum_le_of_forall_le
 intro e he
 exact(lLL _ _ hf).trans (Nat.le_sub_one_of_lt (((mem_restrictSupport_iff K).mp hs he).1))
theorem lLN(h:aAx u f s P Q R)(hf:F∈Source r)
  (hm:lLx u (row P Q R) F)(z:K)(hz:z∈s):run f z F=0:=by
 apply k0L (m:=12) P1.node (zeros u f z)
 · intro i hi;exact repeated hi (lLK h hz) hm
 · exact(lLI (a6J.dN3 h.family z hz) hf).trans_le
    (Nat.mul_le_mul_left 12 (h.family.mass z hz))
theorem lKa(h:aAx u f s P Q R):dOk P Q≤21100:=by
 by_contra! hn
 obtain⟨F,hf,hne,hm⟩:=interpolate h hn
 exact impossible h hn hne hf (lLN h hf hm)
end abk.a5m.Cut.lI1
end
end
section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark abk.Protocol
open a6J.a6M (p σ dN5)
open scoped Classical
variable{u:dNw}{f g h:a5j}{s t:Finset K}{a b n:ℕ}
open cfN
variable{P Q R:dNu}{z:K}{i:I}
variable{E:Type} [CommRing E]
section
theorem lMD(z:K):value z (MvPolynomial.X 0)=Polynomial.X:=by
 rw[dOi,aAM,finSuccEquiv_X_zero,Polynomial.map_X]
theorem lL7(h:degreeOf 2 Q=0)(z c:K):value z (pin 1 c Q)=value c Q:=by
 rw[Q.as_sum,map_sum,map_sum,map_sum]
 refine sum_congr rfl ?_
 intro e he
 have h₂:e 2=0:=Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support _ he).trans_eq h)
 rw[monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
 have hx:value c (MvPolynomial.X 1)=Polynomial.C c:=lMC c 0
 simp[Fin.prod_univ_succ,h₂,hx,lMD,lMB]
def mix(R:dNu)(c z:K):=value z (pin 1 c R)
theorem dNY(R:dNu)(z:K):mix R z z=value z R:=lDU 0 z R
theorem dNZ(h:aAx u f s P Q R)(hi:defect u P Q R i=0)(c z:K):
  Polynomial.eval (P1.node i) (mix R c z) =
   Polynomial.eval (P1.node i) (value z P)*(u 0 i+c*u 1 i) +
   Polynomial.eval (P1.node i) (value c Q)*(u 0 i+z*u 1 i)^p:=by
 have he:=congrArg (point z) (congrArg (pin 0 c) hi)
 have hx:point z (pin 0 c (feed u i))=u 0 i+c*u 1 i:=by simp[point,feed]
 have hy:point z (pin 0 c (feed' u i))=(u 0 i+z*u 1 i)^p:=by
  change _=σ (u 0 i+z*u 1 i)
  simp[point,feed']
 simp only[defect,map_sub,map_add,map_mul,map_zero,hx,hy,←commute] at he
 rw[show(0:Fin 2).succ=1 from rfl,lLe (affine h).1] at he
 rw[mix,lJ6,lJ6]
 have hQ:=congrArg (Polynomial.eval (P1.node i)) (lL7 (affine h).2.2.2.1 z c)
 rw[lJ6] at hQ
 rw[hQ] at he
 exact(sub_eq_zero.mp he).symm
def fvO(Q R:dNu)(z c w:K):=
 value z Q*mix R c w-value c Q*mix R z w
theorem lL8(a b c d e f:E):a*(b*c+d*e)-d*(b*f+a*e)=b*(a*c-d*f):=by
 ring
theorem lLX(h:aAx u f s P Q R)(hi:i∈active u f s)(z c w:K):
  Polynomial.eval (P1.node i) (fvO Q R z c w) =
   Polynomial.eval (P1.node i) (value w P) *
    (Polynomial.eval (P1.node i) (value z Q)*(u 0 i+c*u 1 i) -
     Polynomial.eval (P1.node i) (value c Q)*(u 0 i+z*u 1 i)):=by
 obtain⟨t,ht,ht'⟩:=mem_biUnion.mp (show i∈s.biUnion (zeros u f) from hi)
 have he:=h.aAN t ht i ht'
 rw[fvO,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,
   dNZ h he,dNZ h he]
 exact lL8 _ _ _ _ _ _
end
section
theorem lJb(h:aAx u f s P Q R):237781≤(active u f s).card:=by
 by_contra! hn
 have hl:=(lIQ h.family).lGQ s (Subset.refl _) (Nat.zero_le _) (by omega)
 exact(by decide:¬133021931750570104≤120755205555423613) (h.aaS.trans hl)
theorem lJK(h:aAx u f s P Q R)(z c w y:K):
  (value y P*fvO Q R z c w).natDegree≤199282:=by
 have hw:=Cut.lL2 h
 have ha (t:K):(value t P).natDegree≤22737:=
  (dOj _ _).trans ((le_max_left ..).trans hw)
 have hb (t:K):(value t Q).natDegree≤22737:=
  (dOj _ _).trans ((le_max_right ..).trans hw)
 have hc (t:K):(mix R t w).natDegree≤131071+22737:=
  (dOj _ _).trans ((lLf ..).trans (h.height.trans (Nat.add_le_add_left hw _)))
 exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (ha y)
  ((Polynomial.natDegree_sub_le ..).trans
   (max_le (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hb z) (hc c)))
    (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hb c) (hc z))))))
theorem cross(h:aAx u f s P Q R)(z c w y:K):
  value y P*fvO Q R z c w=value w P*fvO Q R z c y:=by
 by_contra hn
 have hd:=(Polynomial.natDegree_sub_le _ _).trans
  (max_le (lJK h z c w y) (lJK h z c y w))
 have hx:(active u f s).card≤199282:=by
  refine le_trans ?_ hd
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
   (sub_ne_zero.mpr hn) P1.node.injective.injOn
  intro i hi
  rw[Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,lLX h hi,
   lLX h hi,sub_eq_zero,mul_left_comm]
 exact(by decide:¬237781≤199282) ((lJb h).trans hx)
end
section
theorem abE(h:aAx u f s P Q R)(hz:z∈s)(c:K):
  value z Q*num f Q R z c =
   fvO Q R z c z+value z P*(value c Q*f z):=by
 rw[num,lL7 (affine h).2.2.2.1,fvO,dNY,←h.law z hz,mix]
 ring
theorem exchange(h:aAx u f s P Q R)(hz:z∈s)(c w:K):
  value z Q*(value w P*num f Q R z c) =
   value z P*(fvO Q R z c w+value w P*(value c Q*f z)):=by
 rw[mul_left_comm,abE h hz,mul_add,cross h,mul_left_comm (value w P) (value z P),
  ←mul_add]
theorem divide(h:aAx u f s P Q R)(hz:z∈s)(hc:Clear P Q z)(c w:K):
  value z P∣value w P*num f Q R z c:=
 hc.rel.dvd_of_dvd_mul_left ⟨_,exchange h hz c w⟩
variable{L M U:Polynomial K}
theorem azh(hl:L≠0)
  (h₀:∀i:I,Polynomial.eval (P1.node i) L≠0)
  (w:I→K)(hd:U.natDegree≤131071+L.natDegree)
  (he:∀i∈zeros u f z,Polynomial.eval (P1.node i) U=Polynomial.eval (P1.node i) L*w i)
  (hh:L∣M*U):
  ∃V:Polynomial K,V.natDegree≤131071+M.natDegree ∧
   (∀i∈zeros u f z,Polynomial.eval (P1.node i) V=Polynomial.eval (P1.node i) M*w i) ∧
   M*U=L*V:=by
 obtain⟨V,hv⟩:=hh
 refine⟨V,?_,?_,hv⟩
 · by_cases hn:V=0
   · simp[hn]
   have hh':(L*V).natDegree≤M.natDegree+(131071+L.natDegree):=by
    rw[←hv]
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add_left hd _)
   rw[Polynomial.natDegree_mul hl hn] at hh'
   omega
 intro i hi
 apply mul_left_cancel₀ (h₀ i)
 rw[←Polynomial.eval_mul,←hv,Polynomial.eval_mul,he i hi,mul_left_comm]
end
section
def dNv(L:Polynomial K):Prop:= ∀i:I,Polynomial.eval (P1.node i) L≠0
theorem lJz(h:aAx u f s P Q R)(hz:z∈s)(hc:Clear P Q z)
  {M:Polynomial K}(hd:∀c,value z P∣M*num f Q R z c):
  Nonempty (Lift u f z M):=by
 have hn:dNv (value z P):=fun i=>(hc.lKX i).1
 let W:=lift h hz hc.left
 have hv:value z P∣M*W.V:=by
  change _∣M*(num f Q R z 1-num f Q R z 0)
  rw[mul_sub]
  exact dvd_sub (hd 1) (hd 0)
 obtain⟨U,hu,hu',_⟩:=azh hc.left.1 hn (u 0) W.left W.x (hd 0)
 obtain⟨V,hv,hv',_⟩:=azh hc.left.1 hn (u 1) W.right W.y hv
 exact⟨⟨U,V,hu,hv,hu',hv'⟩⟩
end
section
variable{L:Polynomial K}{w:K}
def Lift.read(W:Lift u f z L)(c:K):=W.U+Polynomial.C c*W.V
theorem Lift.cap(W:Lift u f z L)(c:K):
  (W.read c).natDegree≤131071+L.natDegree:=
 (Polynomial.natDegree_add_le ..).trans (max_le W.left
  ((Polynomial.natDegree_C_mul_le ..).trans W.right))
theorem Lift.lJi(W:Lift u f z L)(hi:i∈zeros u f z)(c:K):
  Polynomial.eval (P1.node i) (W.read c) =
   Polynomial.eval (P1.node i) L*(u 0 i+c*u 1 i):=by
 rw[Lift.read,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,W.x i hi,W.y i hi,
  mul_left_comm c,mul_add]
theorem lKn(h:Family u f s)(hz:z∈s){F G:Polynomial K}
  (hf:F.natDegree≤176546)(hg:G.natDegree≤176546)
  (he:∀i∈zeros u f z,Polynomial.eval (P1.node i) F=Polynomial.eval (P1.node i) G):
  F=G:=by
 by_contra hn
 have hx:(zeros u f z).card≤(F-G).natDegree:=by
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero (sub_ne_zero.mpr hn)
   P1.node.injective.injOn
  intro i hi
  rw[Polynomial.eval_sub,he i hi,sub_self]
 exact(by decide:¬176547≤176546)
  ((h.mass z hz).trans (hx.trans ((Polynomial.natDegree_sub_le ..).trans (max_le hf hg))))
theorem Lift.self(W:Lift u f z L)(h:Family u f s)(hz:z∈s)
  (hd:L.natDegree≤22737):W.read z=L*f z:=by
 apply lKn h hz ((W.cap z).trans ((Nat.add_le_add_left hd 131071).trans Dp))
  (Polynomial.natDegree_mul_le.trans ((Nat.add_le_add hd (a6J.dN3 h z hz)).trans
   Dp))
 intro i hi
 have hf:Polynomial.eval (P1.node i) (f z)=u 0 i+z*u 1 i:=
  sub_eq_zero.mp (mem_filter.mp hi).2
 rw[W.lJi hi,Polynomial.eval_mul,hf]
theorem Lift.distinct(W:Lift u f z L)(B:Lift u f w L)(h:Family u f s)
  (hz:z∈s)(hw:w∈s)(hl:L≠0)(hn:dNv L)
  (hd:L.natDegree≤22737)(hu:W.U=B.U)(hv:W.V=B.V):z=w:=by
 by_contra he
 have ha:=W.self h hz hd
 have hb:=B.self h hw hd
 rw[Lift.read,←hu,←hv] at hb
 rw[Lift.read] at ha
 have dv:L∣W.V:=by
  have hh:L∣Polynomial.C (z-w)*W.V:=by
   rw[map_sub,sub_mul,←add_sub_add_left_eq_sub _ _ W.U,ha,hb,←mul_sub]
   exact dvd_mul_right _ _
  have hc:=(isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr he)).map Polynomial.C
  obtain⟨d,hc'⟩:=(hc.dvd:Polynomial.C (z-w)∣1)
  have hv':=dvd_mul_of_dvd_left hh d
  rwa[mul_right_comm,←hc',one_mul] at hv'
 have du:L∣W.U:=by
  rw[←add_sub_cancel_right W.U (Polynomial.C z*W.V),ha]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right dv _)
 exact W.bad h hz hl (fun i _=>hn i) du dv
end
section
variable{w y c:K}
theorem lLZ(h:aAx u f s P Q R)(c:K):(value c P).natDegree≤22737:=
 (dOj _ _).trans ((le_max_left ..).trans (Cut.lL2 h))
theorem lL0(h:aAx u f s P Q R)(c:K):(value c Q).natDegree≤22737:=
 (dOj _ _).trans ((le_max_right ..).trans (Cut.lL2 h))
theorem lLV(h:aAx u f s P Q R)(c d w:K):
  (fvO Q R c d w).natDegree≤176546:=by
 have hm (b:K):(mix R b w).natDegree≤131071+22737:=
  (dOj _ _).trans ((lLf ..).trans (h.height.trans
   (Nat.add_le_add_left (Cut.lL2 h) _)))
 exact(Polynomial.natDegree_sub_le ..).trans
  ((max_le (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (lL0 h c) (hm d)))
   (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (lL0 h d) (hm c)))).trans Dp)
theorem Lift.lLW(W:Lift u f z (value w P))(h:aAx u f s P Q R)
  (hz:z∈s)(c d:K):
  value c Q*W.read d-value d Q*W.read c=fvO Q R c d w:=by
 have hd (b:K):=(W.cap b).trans (Nat.add_le_add_left (lLZ h w) _)
 apply lKn h.family hz ((Polynomial.natDegree_sub_le ..).trans
  ((max_le (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (lL0 h c) (hd d)))
   (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (lL0 h d) (hd c)))).trans
   Dp)) (lLV h c d w)
 intro i hi
 have ha:i∈active u f s:=mem_biUnion.mpr ⟨z,hz,hi⟩
 rw[Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,W.lJi hi,W.lJi hi,
  lLX h ha,mul_sub,mul_left_comm (Polynomial.eval _ (value c Q)),
  mul_left_comm (Polynomial.eval _ (value d Q))]
theorem Lift.kdP(W:Lift u f z (value w P))(B:Lift u f y (value w P))
  (h:aAx u f s P Q R)(hw:Clear P Q w)(hz:z∈s)(hy:y∈s)
  (hc:value c Q≠0)(he:W.read c=B.read c):z=y:=by
 have ht (d:K):W.read d=B.read d:=by
  apply mul_left_cancel₀ hc
  have hh:=(W.lLW h hz c d).trans (B.lLW h hy c d).symm
  rw[he] at hh
  exact sub_left_inj.mp hh
 have ha:W.U=B.U:=by simpa[Lift.read] using ht 0
 have hb:W.V=B.V:=by simpa[Lift.read,ha] using ht 1
 exact W.distinct B h.family hz hy hw.left.1 (fun i=>(hw.lKX i).1)
  (lLZ h w) ha hb
end
section
theorem lKU(R:dNu)(z w:K):mix R z w=value z (pin 2 (σ w) R):=by
 suffices hh:(value w).comp (pin 1 z)=(value z).comp (pin 2 (σ w)) by
  exact DFunLike.congr_fun hh R
 apply MvPolynomial.ringHom_ext
 · intro c
   simp[lMB]
 intro j
 have h₁:value z (MvPolynomial.X 1)=Polynomial.C z:=lMC z 0
 have h₂:value w (MvPolynomial.X 2)=Polynomial.C (σ w):=lMC w 1
 fin_cases j<;>simp[h₁,h₂,lMB,lMD]
def other(f:a5j)(P R:dNu)(z w:K):=mix R z w-value w P*f z
theorem lK8(h:aAx u f s P Q R)(hz:z∈s)(hi:i∈zeros u f z)(w:K):
  Polynomial.eval (P1.node i) (other f P R z w) =
   Polynomial.eval (P1.node i) (value z Q)*(u 0 i+w*u 1 i)^p:=by
 have he:defect u P Q R i=0:=h.aAN z hz i hi
 have hf:Polynomial.eval (P1.node i) (f z)=u 0 i+z*u 1 i:=
  sub_eq_zero.mp (mem_filter.mp hi).2
 rw[other,Polynomial.eval_sub,Polynomial.eval_mul,dNZ h he,hf,add_sub_cancel_left]
theorem lK7(h:aAx u f s P Q R)(hz:z∈s)(w:K):
  (other f P R z w).natDegree≤131071+22737:=by
 have hm:(mix R z w).natDegree≤131071+22737:=
  (dOj _ _).trans ((lLf ..).trans (h.height.trans
   (Nat.add_le_add_left (Cut.lL2 h) _)))
 apply(Polynomial.natDegree_sub_le ..).trans (max_le hm ?_)
 rw[add_comm]
 exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (lLZ h w)
  (a6J.dN3 h.family z hz))
theorem dNP(i:I)(T:Polynomial K):Polynomial.eval (P1.node i) (aNz T) =
  σ (Polynomial.eval (P1.node i) T):=a6J.a6M.conjugate i T
theorem dfI(h:aAx u f s P Q R)(hz:z∈s)(w:K):
  aNz (value z P)*other f P R z w=value z Q*aNz (num f Q R z w):=by
 have hn:=(lK2 h hz w).trans (Nat.add_le_add_left
  ((le_max_left ..).trans (Cut.lL2 h)) 131071)
 apply lKn h.family hz
  (Polynomial.natDegree_mul_le.trans ((Nat.add_le_add
   ((aNB _).le.trans (lLZ h z)) (lK7 h hz w)).trans Dp))
  (Polynomial.natDegree_mul_le.trans ((Nat.add_le_add (lL0 h z)
   ((aNB _).le.trans hn)).trans Dp))
 intro i hi
 rw[Polynomial.eval_mul,Polynomial.eval_mul,dNP,dNP,lK8 h hz hi,
  lK3 h hz hi,map_mul,mul_left_comm]
 rfl
end
section
def tax(P Q R:dNu)(z w:K):=
 aNz (value z P)*mix R z w-value z Q*aNz (mix R w z)
theorem lMc(h:aAx u f s P Q R)(hz:z∈s)(w:K):
  tax P Q R z w=aNz (value z P)*(value w P*f z) -
   value z Q*(aNz (value w Q)*aNz (dN5 f z)):=by
 have hh:=dfI h hz w
 rw[other,num,lL7 (affine h).2.2.2.1,map_sub,map_mul,mul_sub,mul_sub] at hh
 rw[tax,mix,mix]
 rw[mix] at hh
 linear_combination hh
theorem lLk(h:aAx u f s P Q R)(t:Finset K):
  Cost t 3 (lKf P):=by
 obtain⟨ha,hb,_⟩:=affine h
 exact hEN t _ (by omega)
theorem lLl(h:aAx u f s P Q R)(t:Finset K):
  Cost t 3 (lKf Q):=by
 obtain⟨_,_,ha,hb,_⟩:=affine h
 exact hEN t _ (by omega)
theorem lLn(h:aAx u f s P Q R)(t:Finset K)(w:K):
  Cost t 7 (fun z=>tax P Q R z w):=by
 have hr:=(affine h).2.2.2.2
 have hc:Cost t 4 (fun z=>mix R z w):=by
  have ha:=lLf 2 (σ w) R 1
  have hb:=lLf 2 (σ w) R 2
  exact(hEN t (pin 2 (σ w) R) (a:=4) (by omega)).congr (fun z _=>(lKU ..).symm)
 have hd:Cost t 4 (fun z=>mix R w z):=by
  have ha:=lLf 1 w R 1
  have hb:=lLf 1 w R 2
  exact hEN t (pin 1 w R) (by omega)
 exact((lLk h t).aNz.mul hc).sub ((lLl h t).mul hd.aNz)
def dGa(P Q:dNu)(w y:K):=
 value w P*aNz (value y Q)-value y P*aNz (value w Q)
theorem fee(h:aAx u f s P Q R)(hz:z∈s)(w y:K):
  tax P Q R z w*aNz (value y Q)-tax P Q R z y*aNz (value w Q) =
   (aNz (value z P)*dGa P Q w y)*f z:=by
 rw[lMc h hz,lMc h hz,dGa]
 ring
end
section
theorem aeW(h:aAx u f s P Q R)(w y:K):
  value w P*aNz (value y Q)=value y P*aNz (value w Q):=by
 by_contra hn
 have he:dGa P Q w y≠0:=sub_ne_zero.mpr hn
 obtain⟨t,ht,hh,hc⟩:=clean h
 let G:a5j:=fun z=>aNz (value z P)*dGa P Q w y
 have hg:∀z∈t,G z≠0:=fun z hz=>
  mul_ne_zero (Polynomial.map_ne_zero (hc z hz).left.1) he
 have h₁:Cost t 6 G:=(lLk h t).aNz.mul (Cost.const (a:=3) _)
 have h₂:Cost t 7 (fun z=>G z*f z):=by
  have ha:=(lLn h t w).mul (Cost.const (a:=0) (aNz (value y Q)))
  have hb:=(lLn h t y).mul (Cost.const (a:=0) (aNz (value w Q)))
  exact(ha.sub hb).congr (fun z hz=>fee h (ht hz) w y)
 exact(show ¬117915795889157236≤level by decide+kernel)
  (hh.trans (bound (h.family.sub ht) hg h₁ h₂))
variable{w y:K}
theorem lKV(a b c:K):
  σ a*(a*b)+c*σ (a*b)=σ a*(a*b+c*b^p):=by
 rw[map_mul,mul_add,mul_left_comm c]
 rfl
theorem Lift.acu(W:Lift u f z (value w P))(h:aAx u f s P Q R)(hz:z∈s):
  aNz (value w P)*W.read w+value w Q*aNz (W.read w) =
   aNz (value w P)*value w R:=by
 have hu:=(W.cap w).trans (Nat.add_le_add_left (lLZ h w) _)
 have hv:=(dOj w R).trans (h.height.trans (Nat.add_le_add_left (Cut.lL2 h) _))
 have hp:=(aNB _).le.trans (lLZ h w)
 have hq:=lL0 h w
 apply lKn h.family hz ((Polynomial.natDegree_add_le ..).trans
  ((max_le (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp hu))
   (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hq ((aNB _).le.trans hu)))).trans
   Dp))
  (Polynomial.natDegree_mul_le.trans ((Nat.add_le_add hp hv).trans Dp))
 intro i hi
 have he:=dNZ h (h.aAN z hz i hi) w w
 rw[dNY] at he
 rw[Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_mul,
  dNP,dNP,W.lJi hi,he]
 exact lKV _ _ _
theorem Lift.lMt(W:Lift u f z (value w P))(B:Lift u f y (value w P))
  (h:aAx u f s P Q R)(hz:z∈s)(hy:y∈s):
  aNz (value w P)*(W.read w-B.read w) =
   -value w Q*aNz (W.read w-B.read w):=by
 rw[map_sub,mul_sub,mul_sub,neg_mul,neg_mul]
 linear_combination W.acu h hz-B.acu h hy
end
section
theorem lKZ(x y:Polynomial K)(n:ℕ):
  dNE (x*y) n=dNE x n*dNE y n:=by
 induction n with
 | zero=>simp[dNE]
 | succ n ih=>rw[dNE,dNE,dNE,ih,map_mul];ring
theorem lK0(x:Polynomial K)(n:ℕ):
  x*dNE (aNz x) n=dNE x n*aNz^[n] x:=by
 induction n with
 | zero=>simp[dNE]
 | succ n ih=>
  rw[dNE,dNE,Function.iterate_succ_apply',
   ←map_mul,ih,map_mul,mul_assoc]
theorem lK1(x:Polynomial K):dNE (aNz x) 6=dNE x 6:=by
 by_cases hx:x=0
 · rw[hx,map_zero]
 apply mul_left_cancel₀ hx
 rw[lK0,lIU,mul_comm x (dNE ..)]
theorem dN0(h:aAx u f s P Q R)(z:K):
  dNE (value z P) 6=dNE (-value z Q) 6:=by
 obtain⟨t,_,ht,hc⟩:=clean h
 obtain⟨w,hw⟩:=card_pos.mp (lt_of_lt_of_le Dp ht)
 have he:value z P*aNz (-value w Q)=value w P*aNz (-value z Q):=by
  rw[map_neg,map_neg,mul_neg,mul_neg,aeW h z w]
 have hh:=congrArg (fun y=>dNE y 6) he
 rw[lKZ,lKZ,lK1,lK1,(hc w hw).auP,
  mul_comm _ (dNE (-value z Q) 6)] at hh
 exact mul_right_cancel₀ (dNF (neg_ne_zero.mpr (hc w hw).right.1) 6).1 hh
end
end abk.a5m.Orbit
end
end
end
end GroupLegacyPart131
section GroupLegacyPart132
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark abk.Protocol
open a6J.a6M (p σ dN5)
open scoped Classical
variable{u:dNw}{f g h:a5j}{s t:Finset K}{a b n:ℕ}
open cfN
variable{P Q R:dNu}{z:K}{i:I}
variable{E:Type} [CommRing E]
variable{A B S T:Polynomial K}
structure Generator(A B S:Polynomial K):Prop where
 akE:A≠0
 nonzero:S≠0
 dNx:A*S=B*aNz S
 least:∀T:Polynomial K,T≠0→ A*T=B*aNz T→ S.natDegree≤T.natDegree
theorem generator(ha:A≠0)(ht:T≠0)(he:A*T=B*aNz T):
  ∃S,Generator A B S:=by
 have hx:∃n:ℕ, ∃U:Polynomial K,U≠0∧A*U=B*aNz U∧U.natDegree=n:=
  ⟨_,T,ht,he,rfl⟩
 obtain⟨S,hs,hb,hd⟩:=Nat.find_spec hx
 exact⟨S,ha,hs,hb,fun U hu he=>hd.le.trans (Nat.find_min' hx ⟨U,hu,he,rfl⟩)⟩
theorem Generator.ratio(g:Generator A B S)(he:A*T=B*aNz T):
  T*aNz S=aNz T*S:=by
 apply mul_left_cancel₀ g.akE
 rw[←mul_assoc,he,mul_left_comm A,g.dNx,mul_assoc,mul_left_comm B]
theorem Generator.fixed(g:Generator A B S)(he:A*T=B*aNz T):
  σ (T.leadingCoeff/S.leadingCoeff)=T.leadingCoeff/S.leadingCoeff:=by
 have hh:=congrArg Polynomial.leadingCoeff (g.ratio he)
 change (T*S.map σ).leadingCoeff=(T.map σ *S).leadingCoeff at hh
 rw[Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_mul,
  Polynomial.leadingCoeff_map,Polynomial.leadingCoeff_map] at hh
 have hn:=Polynomial.leadingCoeff_ne_zero.mpr g.nonzero
 rw[map_div₀,div_eq_div_iff ((map_ne_zero σ).mpr hn) hn]
 exact hh.symm
theorem Generator.agI(g:Generator A B S):dNv S:=by
 intro i hi
 obtain⟨U,hU⟩:=Polynomial.dvd_iff_isRoot.mpr (show S.IsRoot (P1.node i) from hi)
 let M:=Polynomial.X-Polynomial.C (P1.node i)
 change S=M*U at hU
 have hm:M≠0:=Polynomial.X_sub_C_ne_zero _
 have hf:aNz M=M:=by
  change (Polynomial.X-Polynomial.C (P1.node i)).map σ=_
  rw[Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,
   show σ (P1.node i)=P1.node i from ieG.Native.lEu i]
 have he:=g.dNx
 rw[hU,map_mul,hf,mul_left_comm A,mul_left_comm B] at he
 have hu:U≠0:=right_ne_zero_of_mul (hU ▸ g.nonzero:M*U≠0)
 have hl:=g.least U hu (mul_left_cancel₀ hm he)
 rw[hU,Polynomial.natDegree_mul hm hu,show M.natDegree=1 from
  Polynomial.natDegree_X_sub_C _] at hl
 omega
end abk.a5m.Orbit
end
end
section
set_option maxHeartbeats 145000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark abk.Protocol
open a6J.a6M (p σ dN5)
open scoped Classical
variable{u:dNw}{f g h:a5j}{s t:Finset K}{a b n:ℕ}
open cfN
variable{P Q R:dNu}{z:K}{i:I}
variable{E:Type} [CommRing E]
variable{A B S T:Polynomial K}
theorem Generator.peel(g:Generator A B S)(ht:T≠0)(he:A*T=B*aNz T):
  ∃M,aNz M=M∧(T-S*M).degree<T.degree:=by
 let c:=T.leadingCoeff/S.leadingCoeff
 have hc:c≠0:=div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr ht)
  (Polynomial.leadingCoeff_ne_zero.mpr g.nonzero)
 let j:=T.natDegree-S.natDegree
 let M:=Polynomial.C c*Polynomial.X^j
 have hm:M≠0:=mul_ne_zero (Polynomial.C_ne_zero.mpr hc)
  (pow_ne_zero _ Polynomial.X_ne_zero)
 refine⟨M,?_,Polynomial.degree_sub_lt_left ?_ ht ?_⟩
 · change (Polynomial.C c*Polynomial.X^j).map σ=_
   rw[Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
    show σ c=c from g.fixed he]
 · rw[Polynomial.degree_eq_natDegree ht,
    Polynomial.degree_eq_natDegree (mul_ne_zero g.nonzero hm),
    Polynomial.natDegree_mul g.nonzero hm,
    show M.natDegree=j from Polynomial.natDegree_C_mul_X_pow _ _ hc,
    Nat.add_sub_of_le (g.least T ht he)]
 · rw[Polynomial.leadingCoeff_mul,show M.leadingCoeff=c from
    Polynomial.leadingCoeff_C_mul_X_pow _ _,mul_div_cancel₀ _
     (Polynomial.leadingCoeff_ne_zero.mpr g.nonzero)]
theorem Generator.span(g:Generator A B S)(he:A*T=B*aNz T):
  ∃N:Polynomial K,aNz N=N∧T=S*N:=by
 induction h:T.natDegree using Nat.strong_induction_on generalizing T with
 | ind n ih=>
 by_cases ht:T=0
 · exact⟨0,map_zero _,by rw[mul_zero,ht]⟩
 obtain⟨M,hm,hd⟩:=g.peel ht he
 by_cases hr:T-S*M=0
 · exact⟨M,hm,sub_eq_zero.mp hr⟩
 have hh:A*(T-S*M)=B*aNz (T-S*M):=by
  rw[mul_sub,map_sub,map_mul,hm,mul_sub,he,←mul_assoc A,g.dNx,mul_assoc B (aNz S) M]
 obtain⟨N,hn,hN⟩:=ih (T-S*M).natDegree (((Polynomial.natDegree_lt_natDegree_iff hr).mpr hd).trans_eq h) hh rfl
 exact⟨N+M,by rw[map_add,hn,hm],by rw[mul_add,←hN,sub_add_cancel]⟩
end abk.a5m.Orbit
end
end
section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace abk.a5m.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark abk.Protocol
open a6J.a6M (p σ dN5)
open scoped Classical
variable{u:dNw}{f g h:a5j}{s t:Finset K}{a b n:ℕ}
open cfN
variable{P Q R:dNu}{z:K}{i:I}
variable{E:Type} [CommRing E]
section
variable{w:K}
section
structure Tower(u:dNw) (f:a5j) (s t:Finset K) (P Q R:dNu) (w:K) where
 h:aAx u f s P Q R
 sub:t⊆s
 mass:132973481616967378≤t.card
 good:∀z∈t,Clear P Q z
 center:w∈t
 W:∀z∈t,Lift u f z (value w P)
namespace Tower
variable(T:Tower u f s t P Q R w){y:K}
def base:=T.W w T.center
def step(z:K)(hz:z∈t):=(T.W z hz).read w-T.base.read w
theorem kdP(hz:z∈t)(hy:y∈t)(he:T.step z hz=T.step y hy):
  z=y:=by
 have hc:=T.good w T.center
 exact(T.W z hz).kdP (T.W y hy) T.h hc (T.sub hz) (T.sub hy)
  hc.right.1 (sub_left_inj.mp he)
theorem eqn(hz:z∈t):aNz (value w P)*T.step z hz =
  -value w Q*aNz (T.step z hz):=
 (T.W z hz).lMt T.base T.h (T.sub hz) (T.sub T.center)
include T in
theorem aDU:∃S,Generator (aNz (value w P)) (-value w Q) S:=by
 have hh:1<t.card:=lt_of_lt_of_le Dp T.mass
 obtain⟨z,hz,y,hy,hne⟩:=one_lt_card.mp hh
 have hx:T.step z hz-T.step y hy≠0:=
  sub_ne_zero.mpr fun h=>hne (T.kdP hz hy h)
 apply generator (A:=aNz (value w P)) (Polynomial.map_ne_zero (T.good w T.center).left.1) hx
 rw[map_sub,mul_sub,mul_sub,T.eqn hz,T.eqn hy]
theorem factor(hz:z∈t)(d:K):
  value w Q*((T.W z hz).read d-T.base.read d)=value d Q*T.step z hz:=by
 have hx:=((T.W z hz).lLW T.h (T.sub hz) w d).trans
  (T.base.lLW T.h (T.sub T.center) w d).symm
 rw[step]
 linear_combination hx
end Tower
end
section
structure Descent(u:dNw) (f:a5j) (s t:Finset K) (P Q R:dNu) (w:K)
  extends Tower u f s t P Q R w where
 S:Polynomial K
 initial:Generator (aNz (value w P)) (-value w Q) S
 g:a5j
 fixed:∀z∈t,aNz (g z)=g z
 split:∀z, ∀hz:z∈t,toTower.step z hz=S*g z
theorem descend(T:Tower u f s t P Q R w):
  Nonempty (Descent u f s t P Q R w):=by
 obtain⟨S,hS⟩:=T.aDU
 have hx (z:K) (hz:z∈t):=hS.span (T.eqn hz)
 choose! g hg he using hx
 exact⟨T,S,hS,g,hg,he⟩
namespace Descent
variable(T:Descent u f s t P Q R w){y:K}
theorem inj:Set.InjOn T.g (t:Set K):=by
 intro a ha b hb he
 exact T.toTower.kdP ha hb (by rw[T.split a ha,T.split b hb,he])
theorem degree(hz:z∈t):(T.g z).natDegree ≤
  131071+degreeOf 0 P-T.S.natDegree:=by
 by_cases hg:T.g z=0
 · simp[hg]
 have hd:=(Polynomial.natDegree_sub_le ..).trans (max_le ((T.W z hz).cap w) (T.base.cap w))
 change (T.toTower.step z hz).natDegree≤_ at hd
 rw[T.split z hz,Polynomial.natDegree_mul T.initial.nonzero hg,(T.good w T.center).left.2] at hd
 omega
def lLu(i:I):K:=
 (Polynomial.eval (P1.node i) (value w P)*(u 0 i+w*u 1 i) -
  Polynomial.eval (P1.node i) (T.base.read w))/Polynomial.eval (P1.node i) T.S
theorem lJi(hz:z∈t)(hi:i∈zeros u f z):
  Polynomial.eval (P1.node i) (T.g z)=T.lLu i:=by
 apply(eq_div_iff (T.initial.agI i)).mpr
 have hx:=congrArg (Polynomial.eval (P1.node i)) (T.split z hz)
 rw[Tower.step,Polynomial.eval_sub,Polynomial.eval_mul,(T.W z hz).lJi hi] at hx
 exact(mul_comm ..).trans hx.symm
def word(i:I):=if i∈active u f t then T.lLu i else 0
theorem hit(hz:z∈t)(hi:i∈zeros u f z):
  Polynomial.eval (P1.node i) (T.g z)=T.word i:=by
 rw[word,if_pos (show i∈active u f t from mem_biUnion.mpr ⟨z,hz,hi⟩)]
 exact T.lJi hz hi
theorem prime(i:I):σ (T.word i)=T.word i:=by
 by_cases hi:i∈active u f t
 · obtain⟨z,hz,hx⟩:=mem_biUnion.mp (show i∈t.biUnion (zeros u f) from hi)
   rw[←T.hit hz hx,←dNP,T.fixed z hz]
 rw[word,if_neg hi,map_zero]
end Descent
end
section
def marks(r:I→K)(H:Polynomial K):=univ.filter fun i=>
 Polynomial.eval (P1.node i) H=r i
structure Packet(r:I→K) (g:a5j) (t:Finset K) (d:ℕ):Prop where
 inj:Set.InjOn g (t:Set K)
 degree:∀z∈t,(g z).natDegree≤d
 mass:∀z∈t,176547≤(marks r (g z)).card
 aaS:132973481616967378≤t.card
structure Scalar(r:I→K) (g:a5j) (t:Finset K) (d:ℕ):Prop
  extends Packet r g t d where
 prime:∀i,σ (r i)=r i
 fixed:∀z∈t,aNz (g z)=g z
theorem Descent.scalar(T:Descent u f s t P Q R w):
  Scalar T.word T.g t (131071+degreeOf 0 P-T.S.natDegree):=by
 refine⟨⟨T.inj,fun _ hz=>T.degree hz,?_,T.mass⟩,T.prime,T.fixed⟩
 intro z hz
 apply(T.h.family.mass z (T.sub hz)).trans
 exact card_le_card (fun i hi=>mem_filter.mpr ⟨mem_univ i,T.hit hz hi⟩)
end
end
section
variable{w y c:K}{L:Polynomial K}
theorem Lift.label(W:Lift u f z L)(h:Family u f s)(hz:z∈s)
  (hl:L≠0)(hn:dNv L)(hd:L.natDegree≤22737):
  L∣W.read c↔z=c:=by
 have hx:L∣W.read z:=by rw[W.self h hz hd];exact dvd_mul_right _ _
 refine⟨fun hc=> ?_,fun he=>he ▸ hx⟩
 by_contra he
 have dv:L∣W.V:=by
  have hh:L∣Polynomial.C (z-c)*W.V:=by
   rw[map_sub,sub_mul,←add_sub_add_left_eq_sub _ _ W.U]
   exact dvd_sub hx hc
  have ht:=(isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr he)).map Polynomial.C
  obtain⟨a,ha⟩:=(ht.dvd:Polynomial.C (z-c)∣1)
  have hv:=dvd_mul_of_dvd_left hh a
  rwa[mul_right_comm,←ha,one_mul] at hv
 have du:L∣W.U:=by
  rw[←add_sub_cancel_right W.U (Polynomial.C z*W.V)]
  exact dvd_sub hx (dvd_mul_of_dvd_right dv _)
 exact W.bad h hz hl (fun i _=>hn i) du dv
namespace Descent
variable(T:Descent u f s t P Q R w)
theorem gap(hz:z∈t)(hy:y∈t)(c:K):
  value w Q*((T.W z hz).read c-(T.W y hy).read c) =
   value c Q*T.S*(T.g z-T.g y):=by
 have ha:=T.toTower.factor hz c
 have hb:=T.toTower.factor hy c
 rw[T.split z hz] at ha
 rw[T.split y hy] at hb
 linear_combination ha-hb
theorem pole(hz:z∈t)(hy:y∈t)
  (hd:value w P∣value y Q*T.S*(T.g z-T.g y)):z=y:=by
 have hc:=T.good w T.center
 have hh:=T.h.family
 have he:=lLZ T.h w
 rw[←T.gap hz hy y] at hd
 have hl:=hc.rel.dvd_of_dvd_mul_left hd
 apply((T.W z hz).label hh (T.sub hz) hc.left.1 (fun i=>(hc.lKX i).1) he).mp
 have ha:value w P∣(T.W y hy).read y:=by
  rw[(T.W y hy).self hh (T.sub hy) he]
  exact dvd_mul_right _ _
 exact(sub_add_cancel _ _:(T.W z hz).read y-(T.W y hy).read y +
  (T.W y hy).read y=_ ) ▸ dvd_add hl ha
end Descent
end
section
variable{w y:K}
structure Conductor(T:Descent u f s t P Q R w) where
 H:Polynomial K
 L:Polynomial K
 U:Polynomial K
 nr:value w P=H*L
 dr:T.S=H*U
 rel:IsCoprime L U
theorem conductor(T:Descent u f s t P Q R w):Nonempty (Conductor T):=by
 let H:=EuclideanDomain.gcd (value w P) T.S
 obtain⟨L,hL⟩:=EuclideanDomain.gcd_dvd_left (value w P) T.S
 obtain⟨U,hU⟩:=EuclideanDomain.gcd_dvd_right (value w P) T.S
 change value w P=H*L at hL
 change T.S=H*U at hU
 have hn:H≠0:=left_ne_zero_of_mul (hU ▸ T.initial.nonzero:H*U≠0)
 refine⟨H,L,U,hL,hU,?_⟩
 let A:=EuclideanDomain.gcdA (value w P) T.S
 let B:=EuclideanDomain.gcdB (value w P) T.S
 have he:H=value w P*A+T.S*B:=EuclideanDomain.gcd_eq_gcd_ab _ _
 refine⟨A,B,mul_left_cancel₀ hn ?_⟩
 rw[mul_one,mul_add,mul_comm A,mul_comm B, ←mul_assoc, ←mul_assoc H U,
  ←hL,←hU,←he]
namespace Conductor
variable{T:Descent u f s t P Q R w}(C:Conductor T)
theorem lKl:C.H≠0:=left_ne_zero_of_mul (C.dr ▸ T.initial.nonzero:C.H*C.U≠0)
theorem lMu:C.U≠0:=right_ne_zero_of_mul (C.dr ▸ T.initial.nonzero:C.H*C.U≠0)
theorem lKw:C.L≠0:=right_ne_zero_of_mul
 (C.nr ▸ (T.good w T.center).left.1:C.H*C.L≠0)
theorem eqn:aNz C.L*(C.H*C.U)= -value w Q*aNz C.U:=by
 have he:=T.initial.dNx
 rw[C.nr,C.dr,map_mul,map_mul,mul_assoc,mul_left_comm (-value w Q)] at he
 exact mul_left_cancel₀ (show aNz C.H≠0 from Polynomial.map_ne_zero C.lKl) he
theorem lJe:aNz C.L∣value w Q:=by
 have hd:aNz C.L∣ -value w Q*aNz C.U:=
  C.eqn ▸ dvd_mul_right (aNz C.L) (C.H*C.U)
 exact dvd_neg.mp ((C.rel.map aNz).dvd_of_dvd_mul_right hd)
theorem adj:IsCoprime C.L (aNz C.L):=
 ((T.good w T.center).rel.of_isCoprime_of_dvd_left (show C.L∣value w P from
  ⟨C.H,C.nr.trans (mul_comm ..)⟩)).of_isCoprime_of_dvd_right C.lJe
theorem lKk:C.H∣aNz C.U:=by
 have hd:C.H∣value w Q*aNz C.U:=by
  rw[←dvd_neg,←neg_mul,←C.eqn]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
 exact((T.good w T.center).rel.of_isCoprime_of_dvd_left
  (show C.H∣value w P from ⟨C.L,C.nr⟩)).dvd_of_dvd_mul_left hd
end Conductor
end
section
namespace Conductor
variable{w y:K}{T:Descent u f s t P Q R w}(C:Conductor T)
theorem lJW(hz:z∈t)(hy:y∈t)(c:K):
  aNz C.L∣value c Q*(T.g z-T.g y):=by
 have he:=congrArg (fun x=>x*aNz C.U) (T.gap hz hy c)
 rw[mul_right_comm (value w Q), ←neg_neg (value w Q*_), ←neg_mul, ←C.eqn,
   C.dr] at he
 apply(C.rel.map aNz).dvd_of_dvd_mul_right
 refine⟨-((T.W z hz).read c-(T.W y hy).read c),?_⟩
 apply mul_left_cancel₀ (mul_ne_zero C.lKl C.lMu)
 linear_combination -he
theorem lKh(hz:z∈t)(hy:y∈t)
  (hd:C.L∣T.g z-T.g y):z=y:=by
 apply T.pole hz hy
 rw[C.nr,C.dr]
 obtain⟨G,hG⟩:=hd
 rw[hG]
 exact⟨value y Q*C.U*G,by ring⟩
theorem lKm:C.H.natDegree≤C.U.natDegree:=
 (Polynomial.natDegree_le_of_dvd C.lKk (Polynomial.map_ne_zero C.lMu)).trans
  (aNB C.U).le
theorem size:
  degreeOf 0 P=C.H.natDegree+C.L.natDegree ∧
  T.S.natDegree=C.H.natDegree+C.U.natDegree:=by
 constructor
 · rw[←(T.good w T.center).left.2,C.nr,Polynomial.natDegree_mul C.lKl C.lKw]
 rw[C.dr,Polynomial.natDegree_mul C.lKl C.lMu]
end Conductor
end
section
variable{w y:K}{T:Descent u f s t P Q R w}
section
structure Kernel(C:Conductor T) where
 M:Polynomial K
 B:Polynomial K
 prod:C.L=M*B
 gap:∀z∈t,M∣T.g z-T.g w
 fixed:∀c:K,aNz B∣value c Q
namespace Kernel
variable{C:Conductor T}(G:Kernel C)
theorem lKQ:G.M≠0:=
 left_ne_zero_of_mul (G.prod ▸ C.lKw:G.M*G.B≠0)
theorem dNz:G.B≠0:=
 right_ne_zero_of_mul (G.prod ▸ C.lKw:G.M*G.B≠0)
theorem a7i:1≤G.B.natDegree:=by
 by_contra! hn
 have hh:IsUnit G.B:=by
  rw[Polynomial.isUnit_iff_degree_eq_zero,Polynomial.degree_eq_natDegree G.dNz,
   show G.B.natDegree=0 by omega]
  rfl
 have hx:t.card≤1:=by
  apply card_le_one.mpr
  intro z hz y hy
  apply C.lKh hz hy
  rw[G.prod,←sub_sub_sub_cancel_right (T.g z) (T.g y) (T.g w)]
  have hd:=mul_dvd_mul (dvd_refl G.M) (hh.dvd:G.B∣1)
  rw[mul_one] at hd
  exact hd.trans (dvd_sub (G.gap z hz) (G.gap y hy))
 have he:=T.mass
 omega
end Kernel
end
section
namespace Kernel
variable{C:Conductor T}(G:Kernel C)
theorem alA:C.L.natDegree=G.M.natDegree+G.B.natDegree:=by
 rw[G.prod,Polynomial.natDegree_mul G.lKQ G.dNz]
theorem agI:dNv G.M:=by
 intro i
 have hh:=((T.good w T.center).lKX i).1
 rw[C.nr,G.prod,Polynomial.eval_mul,Polynomial.eval_mul] at hh
 exact left_ne_zero_of_mul (right_ne_zero_of_mul hh)
theorem sep:IsCoprime G.M (aNz G.M):=by
 have hd:G.M∣C.L:=⟨G.B,G.prod⟩
 exact(C.adj.of_isCoprime_of_dvd_left hd).of_isCoprime_of_dvd_right (map_dvd aNz hd)
def ajE:=G.M*aNz G.M
theorem dNW:G.ajE≠0:=mul_ne_zero G.lKQ (Polynomial.map_ne_zero G.lKQ)
theorem dNX:dNv G.ajE:=by
 intro i
 rw[ajE,Polynomial.eval_mul,dNP]
 exact mul_ne_zero (G.agI i) ((map_ne_zero σ).mpr (G.agI i))
theorem dNV:G.ajE.natDegree=2*G.M.natDegree:=by
 rw[ajE,Polynomial.natDegree_mul G.lKQ (show aNz G.M≠0 from Polynomial.map_ne_zero G.lKQ),
  aNB,two_mul]
theorem lKJ(hz:z∈t):G.ajE∣T.g z-T.g w:=by
 have hh:=map_dvd aNz (G.gap z hz)
 rw[map_sub,T.fixed z hz,T.fixed w T.center] at hh
 exact G.sep.mul_dvd (G.gap z hz) hh
def fee:=C.U.natDegree+G.M.natDegree
end Kernel
end
section
theorem Tower.uniform(T₀:Tower u f s t P Q R w)(hz:z∈t)(c d:K):
  value w P∣value c P*(T₀.W z hz).read d:=by
 obtain⟨L⟩:=lJz T₀.h (T₀.sub hz) (T₀.good z hz)
  (fun a=>divide T₀.h (T₀.sub hz) (T₀.good z hz) a c)
 have hd (a b:K) (V:Lift u f z (value b P)):
   (value a P*V.read d).natDegree≤176546:=
  Polynomial.natDegree_mul_le.trans
   ((Nat.add_le_add (lLZ T₀.h a)
    ((V.cap d).trans (Nat.add_le_add_left (lLZ T₀.h b) 131071))).trans Dp)
 refine⟨L.read d,lKn T₀.h.family (T₀.sub hz) (hd c w _) (hd w c _) ?_⟩
 intro i hi
 rw[Polynomial.eval_mul,Polynomial.eval_mul,Lift.lJi _ hi,L.lJi hi,mul_left_comm]
namespace Conductor
variable(C:Conductor T)
theorem div_left(hz:z∈t)(c:K):
  C.L∣value c P*(T.g z-T.g w):=by
 have hv:value w P∣value c P*(T.S*(T.g z-T.g w)):=by
  rw[mul_sub,←T.split z hz,←T.split w T.center,Tower.step,Tower.step,
   sub_sub_sub_cancel_right,mul_sub]
  exact dvd_sub (T.toTower.uniform hz c w) (T.toTower.uniform T.center c w)
 rw[C.nr,C.dr,mul_assoc C.H,mul_left_comm (value c P),mul_left_comm (value c P) C.U] at hv
 exact C.rel.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left C.lKl).mp hv)
theorem both:∃G:Kernel C, ∀c:K,G.B∣value c P:=by
 let U:Set (Polynomial K):=insert C.L {F | ∃z∈t,F=T.g z-T.g w}
 let J:=Ideal.span U
 let M:=Submodule.IsPrincipal.generator J
 have hx (V:Polynomial K) (hV:V∈U):M∣V:=
  (Submodule.IsPrincipal.mem_iff_generator_dvd J).mp (Ideal.subset_span hV)
 obtain⟨B,hB⟩:=hx C.L (Set.mem_insert ..)
 have hm:M≠0:=left_ne_zero_of_mul (hB ▸ C.lKw:M*B≠0)
 have hdiv (psi:Polynomial K →+* Polynomial K) (N:Polynomial K)
   (hn:psi M≠0)(hs:∀z∈t,psi C.L∣N*psi (T.g z-T.g w)):
   psi B∣N:=by
  have hstep (F:Polynomial K) (hF:F∈J):psi C.L∣N*psi F:=by
   induction hF using Submodule.span_induction with
   | mem V hv=>
    rcases Set.mem_insert_iff.mp hv with rfl | ⟨z,hz,rfl⟩
    · exact dvd_mul_left _ _
    exact hs z hz
   | zero=>rw[map_zero,mul_zero];exact dvd_zero _
   | add x y _ _ hx hy=>rw[map_add,mul_add];exact dvd_add hx hy
   | smul a x _ ih=>
    rw[smul_eq_mul,map_mul,mul_left_comm]
    exact dvd_mul_of_dvd_right ih _
  have hh:=hstep M ((Submodule.IsPrincipal.mem_iff_generator_dvd J).mpr dvd_rfl)
  rw[hB,map_mul,mul_comm N] at hh
  exact(mul_dvd_mul_iff_left hn).mp hh
 have hr (c:K):aNz B∣value c Q:=by
  refine hdiv aNz (value c Q) (Polynomial.map_ne_zero hm) (fun z hz=> ?_)
  rw[map_sub,T.fixed z hz,T.fixed w T.center]
  exact C.lJW hz T.center c
 refine⟨⟨M,B,hB,fun z hz=>hx _ (Set.mem_insert_of_mem _ ⟨z,hz,rfl⟩),hr⟩,fun c=> ?_⟩
 exact hdiv (RingHom.id _) _ hm (fun z hz=>C.div_left hz c)
end Conductor
end
end
section
variable{w:K}{T:Descent u f s t P Q R w}{C:Conductor T}
namespace Kernel
variable(G:Kernel C)
theorem lJo:G.B.natDegree≤22737:=by
 have he:=G.alA
 have hs:=C.size.1
 have hh:=(le_max_left ..).trans (Cut.lL2 T.h)
 omega
theorem lJm:dNv G.B:=by
 intro i
 have hh:=((T.good w T.center).lKX i).1
 rw[C.nr,G.prod,Polynomial.eval_mul,Polynomial.eval_mul] at hh
 exact right_ne_zero_of_mul (right_ne_zero_of_mul hh)
theorem lJl:IsCoprime G.B (aNz G.B):=by
 have hd:G.B∣C.L:=⟨G.M,G.prod.trans (mul_comm ..)⟩
 exact(C.adj.of_isCoprime_of_dvd_left hd).of_isCoprime_of_dvd_right (map_dvd aNz hd)
end Kernel
end
end abk.a5m.Orbit
end
end
end
end GroupLegacyPart132
