import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import ProximityPrize.SubmissionBinaryLower.FactorAssemblyS36410
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleHybridProfile6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.hDI
open scoped BigOperators
set_option maxHeartbeats 1200000
private lemma nuc(n:ℕ)(A B C D:ℤ):
  6*(∑ j∈Finset.range n,(A-B*j)*(C-D*j))=
   6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Finset.sum_range_succ,mul_add,ih]
  push_cast
  ring
lemma fk5(n A B C D:ℕ)(c: ∀ j< n,B*j<=A)(d: ∀ j< n,D*j<=C):
  6*((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
   6*n*A*C-3*n*(n-1)*(A*D+B*C)+n*(n-1)*(2*n-1)*B*D:=by
 have b:((∑ j∈Finset.range n,(A-B*j)*(C-D*j):ℕ):ℤ)=
   ∑ j∈Finset.range n,((A:ℤ)-B*j)*((C:ℤ)-D*j):=by
  rw[Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j e
  have a:=Finset.mem_range.mp e
  rw[Nat.cast_mul,Nat.cast_sub (c j a),Nat.cast_sub (d j a),Nat.cast_mul,Nat.cast_mul]
 rw[b,nuc]
end ProximityPrize.SubmissionBinaryLower.hDI
namespace ProximityPrize.SubmissionBinaryLower.ujq
section
open uwO dgY
open hDI (fk5)
open scoped BigOperators
set_option maxRecDepth 6200
set_option maxHeartbeats 2000000
abbrev mG:ℕ:=16002
abbrev sG:ℕ:=2404
abbrev dG:ℕ:=23218
abbrev WG:ℕ:=24346023401
abbrev asA(q:ℕ):ℕ:=269403618*q
def aAT(q k:ℕ):ℕ:=
 ∑ j∈Finset.range k,(k-j)*(asA q+1-q*j)
def cAd(q:ℕ):ℕ:=
 ∑ j∈Finset.range (dG+1),(WG+1-1048575*j)*(asA q+1-q*j)
def bO6(q:ℕ):ℕ:=
 2890810*(2*(asA q-q*mG+1))+6961070480*(40*q)
lemma select{I:Type*} [DecidableEq I](E₀ c a:Finset I)
  (EV:599280<=2*E₀.card+c.card+6*a.card):
  ∃ (E F B:Finset I)(half:ℕ),E⊆E₀/\F⊆c/\B⊆a /\
   F.card=2*half /\
   ((E.card+half+3*B.card=299640)\/(E.card=0/\half=0/\B.card=99880)):=by
 by_cases d:99880<=a.card
 ·obtain⟨B,bs,bc⟩:=Finset.exists_subset_card_eq d
  exact⟨∅, ∅,B,0,Finset.empty_subset _,Finset.empty_subset _,bs,rfl,Or.inr ⟨rfl,rfl,bc⟩⟩
 ·let b:=a.card
  let e:=min E₀.card (299640-3*b)
  let h:=299640-3*b-e
  have f:2*h<=c.card:=by
   unfold h e b
   omega
  obtain⟨E,es,ec⟩:=Finset.exists_subset_card_eq (min_le_left E₀.card (299640-3*b))
  obtain⟨F,fs,fc⟩:=Finset.exists_subset_card_eq f
  refine⟨E,F,a,h,es,fs,subset_rfl,fc,Or.inl ?_⟩
  rw[ec]
  unfold h e b
  omega
def aAV{I:Type*} [DecidableEq I](E:Finset I)(i:I):ℕ:=
 if i∈E then 2404 else 1202
def a5q{I:Type*} [DecidableEq I](E:Finset I)(i:I):ℕ:=
 if i∈E then 2 else 4
def primary{I:Type*} [DecidableEq I](E F B:Finset I)(i:I):ℕ:=
 mG+(if i∈E∪F then aAV E i else 0)+(if i∈B then 7212 else 0)
private lemma nvW:(∑ l:Fin 2404,(2404-l.val))=2890810:=by decide+kernel
private lemma nvX:(∑ l:Fin 1202,(1202-l.val))=723003:=by decide+kernel
private lemma hXV(q k:ℕ)(f:q=1\/q=2)(l:k<=40000)(b:ℤ)
  (c:6*b=6*(k:ℤ)*(k:ℤ)*((asA q+1:ℕ):ℤ) -
    3*(k:ℤ)*((k:ℤ)-1)*((k:ℤ)*(q:ℤ)+((asA q+1:ℕ):ℤ)) +
    (k:ℤ)*((k:ℤ)-1)*(2*(k:ℤ)-1)*(q:ℤ)):
  (aAT q k:ℤ)=b:=by
 have d (j:ℕ)(h:j< k):q*j<=asA q+1:=by
  unfold asA;rcases f with rfl|rfl<;>omega
 have a:=fk5 k k 1 (asA q+1) q (by intro j e;simpa using e.le) d
 simp only[one_mul] at a
 change 6*(aAT q k:ℤ)=_ at a
 have g:6*(aAT q k:ℤ)=6*b:=by
  rw[a,c]
  ring
 omega
private lemma nug(q:ℕ)(c:q=1\/q=2):
  (cAd q:ℤ)=76144095053929806020880*(q:ℤ)-282647585674713*(q-1):=by
 have w (j:ℕ)(h:j< dG+1):1048575*j<=WG+1:=by unfold dG WG at *;omega
 have b (j:ℕ)(h:j< dG+1):q*j<=asA q+1:=by unfold dG asA at *;rcases c with rfl|rfl<;>omega
 have a:=fk5 (dG+1) (WG+1) 1048575 (asA q+1) q w b
 change 6*(cAd q:ℤ)=_ at a
 generalize (cAd q:ℤ)=v at a ⊢
 rcases c with rfl|rfl<;>norm_num[dG,WG,asA] at a ⊢<;>omega
private lemma m4L(q:ℕ)(a:q=1\/q=2):
  (aAT q mG:ℤ)=34493757262274856*(q:ℤ)-128040003*(q-1):=
 hXV q mG a (by decide) _ (by rcases a with rfl|rfl<;>norm_num[mG,asA])
private lemma nT9(q:ℕ)(a:q=1\/q=2):
  (aAT q 17204:ℤ)=39870189190145380*(q:ℤ)-147997410*(q-1):=
 hXV q 17204 a (by decide) _ (by rcases a with rfl|rfl<;>norm_num[asA])
private lemma m5X(q:ℕ)(a:q=1\/q=2):
  (aAT q (mG+sG):ℤ)=45635831687953564*(q:ℤ)-169399621*(q-1):=
 hXV q (mG+sG) a (by decide) _ (by rcases a with rfl|rfl<;>norm_num[mG,sG,asA])
private lemma nTG(q:ℕ)(a:q=1\/q=2):
  (aAT q (mG+3*sG):ℤ)=72590472645474740*(q:ℤ)-269456505*(q-1):=
 hXV q (mG+3*sG) a (by decide) _ (by rcases a with rfl|rfl<;>norm_num[mG,sG,asA])
private lemma nTN:
 (∑ l:Fin 2404,(2404-l.val)*(dG-mG-(2+1)*(2404-l.val)+1))=6961070480:=by decide+kernel
private lemma nTR:
 (∑ l:Fin 1202,(1202-l.val)*(dG-mG-(4+1)*(1202-l.val)+1))=2319875626:=by decide+kernel
private lemma nUl(q:ℕ):
  bhZ (asA q-q*mG) (dG-mG) (40*q) 2 2404=bO6 q:=by
 unfold bhZ bO6
 rw[nvW,nTN]
lemma l9E(q:ℕ)(c:q=1\/q=2):
  2*(aAT q 17204+bhZ (asA q-q*mG) (dG-mG) (40*q) 4 1202) <=
   aAT q (mG+sG)+bO6 q+aAT q mG:=by
 have b:=m4L q c
 have a:=m5X q c
 have d:=nT9 q c
 apply(Int.ofNat_le).mp
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
 rw[b,a,d]
 unfold bhZ
 rw[nvX,nTR]
 rcases c with rfl|rfl<;>norm_num[asA,mG,dG,bO6]
lemma iPj(q e b:ℕ)(c:q=1\/q=2)(k:e+b<=2097152)
  (a:e+3*b=299640\/(e=0/\b=99880)):
  (2097152-e-b)*aAT q mG+e*(aAT q (mG+sG)+bO6 q)+b*aAT q (mG+3*sG)<cAd q:=by
 apply Int.ofNat_lt.mp
 have f:((2097152-e-b:ℕ):ℤ)=(2097152:ℤ)-(e:ℤ)-(b:ℤ):=by omega
 have g:(0:ℤ)<=(b:ℤ):=by positivity
 have j:(0:ℤ)<=(e:ℤ):=by positivity
 simp only[Nat.cast_add,Nat.cast_mul]
 rw[f,m4L q c,m5X q c,nTG q c,nug q c]
 unfold bO6
 rcases a with h | ⟨rfl,rfl⟩
 ·have d:(e:ℤ)+3*(b:ℤ)=299640:=by exact_mod_cast h
  rcases c with rfl|rfl<;>norm_num[asA,mG,dG]<;>linarith only[d,g,j]
 ·rcases c with rfl|rfl<;>norm_num[asA,mG,dG]
lemma mGK(q:ℕ):
  Fintype.card (utQ.aJR 1048575 q WG (asA q) dG)=cAd q:=by
 rw[utQ.hGx,cAd]
 apply Finset.sum_congr rfl
 intro j d
 have c:j<=23218:=Nat.lt_succ_iff.mp (Finset.mem_range.mp d)
 have a:1048575*j<=WG:=by change 1048575*j<=24346023401;omega
 have b:q*j<=asA q:=by
  unfold asA
  rw[Nat.mul_comm 269403618 q]
  exact Nat.mul_le_mul_left q (by omega)
 rw[show WG-1048575*j+1=WG+1-1048575*j by omega,
  show asA q-q*j+1=asA q+1-q*j by omega]
private lemma nTu{I:Type*} [DecidableEq I] [Fintype I](c:Fintype.card I=2097152)
  (q:ℕ)(E F B:Finset I)(g:Disjoint E F)(r:Disjoint E B)(s:Disjoint F B):
  Fintype.card (bGO (primary E F B) q (asA q))=
   (2097152-E.card-F.card-B.card)*aAT q mG+E.card*aAT q (mG+sG)+
    F.card*aAT q 17204+B.card*aAT q (mG+3*sG):=by
 have p:Disjoint (E∪F) B:=Finset.disjoint_union_left.mpr ⟨r,s⟩
 rw[hOf]
 have o (i:I):
   (∑ j∈Finset.range (primary E F B i),(primary E F B i-j)*(asA q-q*j+1)) =
    aAT q (primary E F B i):=by
  unfold aAT
  apply Finset.sum_congr rfl
  intro j x
  have t:=Finset.mem_range.mp x
  have b:q*j<=asA q:=by
   unfold asA
   rw[Nat.mul_comm 269403618 q]
   apply Nat.mul_le_mul_left
   unfold primary aAV mG at t
   split_ifs at t<;>omega
  rw[show asA q-q*j+1=asA q+1-q*j by omega]
 simp only[o]
 let R:=(Finset.univ:Finset I) \ ((E∪F)∪B)
 have e:(Finset.univ:Finset I)=R∪((E∪F)∪B):=by simp[R,Finset.sdiff_union_of_subset]
 have split:Disjoint R ((E∪F)∪B):=Finset.sdiff_disjoint
 have z:R.card=2097152-E.card-F.card-B.card:=by
  unfold R
  rw[Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,c,
   Finset.card_union_of_disjoint p,Finset.card_union_of_disjoint g,Nat.sub_sub,Nat.sub_sub]
  omega
 rw[e,Finset.sum_union split,Finset.sum_union p,Finset.sum_union g]
 have w:(∑ i∈R,aAT q (primary E F B i))=R.card*aAT q mG:=by
  rw[show R.card*aAT q mG=∑ _i∈R,aAT q mG by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl
  intro i a
  have n:=(Finset.mem_sdiff.mp a).2
  have f:i∉B:=fun h=>n (Finset.mem_union_right _ h)
  have d:i∉E∪F:=fun h=>n (Finset.mem_union_left _ h)
  simp[primary,d,f]
 have u:(∑ i∈E,aAT q (primary E F B i))=E.card*aAT q (mG+sG):=by
  rw[show E.card*aAT q (mG+sG)=∑ _i∈E,aAT q (mG+sG) by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl
  intro i a
  have m:i∉B:=fun k=>Finset.disjoint_left.mp r a k
  simp[primary,aAV,a,m,sG]
 have v:(∑ i∈F,aAT q (primary E F B i))=F.card*aAT q 17204:=by
  rw[show F.card*aAT q 17204=∑ _i∈F,aAT q 17204 by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl
  intro i a
  have y:i∉E:=fun l=>Finset.disjoint_left.mp g l a
  have m:i∉B:=fun k=>Finset.disjoint_left.mp s a k
  simp[primary,aAV,y,a,m,mG]
 have f:(∑ i∈B,aAT q (primary E F B i))=B.card*aAT q (mG+3*sG):=by
  rw[show B.card*aAT q (mG+3*sG)=∑ _i∈B,aAT q (mG+3*sG) by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl
  intro i a
  have n:i∉E∪F:=fun l=>Finset.disjoint_left.mp p l a
  simp[primary,a,n,sG]
 rw[w,u,v,f,z]
 ring
lemma dimension{I:Type*} [DecidableEq I] [Fintype I](b:Fintype.card I=2097152)
  (q:ℕ)(p:q=1\/q=2)(E F B:Finset I)
  (j:Disjoint E F)(l:Disjoint E B)(m:Disjoint F B)
  (a:ℕ)(c:F.card=2*a)
  (e:(E.card+a+3*B.card=299640)\/(E.card=0/\a=0/\B.card=99880)):
  Fintype.card (bGO (primary E F B) q (asA q))+
   (∑ i∈E∪F,bhZ (asA q-q*mG) (dG-mG) (40*q) (a5q E i) (aAV E i)) <
    Fintype.card (utQ.aJR 1048575 q WG (asA q) dG):=by
 rw[mGK,nTu b q E F B j l m,Finset.sum_union j]
 have r:(∑ i∈E,bhZ (asA q-q*mG) (dG-mG) (40*q) (a5q E i) (aAV E i))=
   E.card*bO6 q:=by
  rw[show E.card*bO6 q=∑ _i∈E,bO6 q by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl
  intro i k
  simpa [a5q,aAV,k] using nUl q
 have s:(∑ i∈F,bhZ (asA q-q*mG) (dG-mG) (40*q) (a5q E i) (aAV E i))=
   F.card*bhZ (asA q-q*mG) (dG-mG) (40*q) 4 1202:=by
  rw[show F.card*bhZ (asA q-q*mG) (dG-mG) (40*q) 4 1202=
   ∑ _i∈F,bhZ (asA q-q*mG) (dG-mG) (40*q) 4 1202 by simp[nsmul_eq_mul]]
  apply Finset.sum_congr rfl
  intro i k
  have u:i∉E:=fun o=>Finset.disjoint_left.mp j o k
  simp[a5q,aAV,u]
 rw[r,s]
 have n:E.card+F.card+B.card<=2097152:=by
  have t:=(Finset.card_le_univ ((E∪F)∪B))
  rw[Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨l,m⟩),
   Finset.card_union_of_disjoint j,b] at t
  exact t
 have d:=iPj q (E.card+a) B.card p (by omega)
  (e.imp (fun h=>by omega) (fun⟨o,hh,hb⟩=> ⟨by omega,hb⟩))
 have f:=Nat.mul_le_mul_left a (l9E q p)
 have g:2097152-(E.card+a)-B.card=(2097152-E.card-F.card-B.card)+a:=by omega
 rw[g] at d
 simp only[c]
 rw[c] at d
 apply lt_of_le_of_lt ?_ d
 nlinarith only[f]
end
section
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucK ucZ ucb
open ubx (A)
open ubx (ufs linePow udz)
open dgY ueK
open urL (aGo)
open scoped BigOperators Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
noncomputable def twiceCharge {a b:I->K}{q:ℕ}(f:Model a b q):ℕ:=
 2*(uc1.exceptions f).card+(uld.avd f).card +
  6*(uc1.forced f).card
abbrev dxp(q:ℕ):ℕ:=6130900000000000000*q
private def m6b(q:ℕ):Og.aax:=
 ⟨true,2211,11129525746,140,67,427779,22752307018,(if q=1 then 33879735612 else 56384412726),0,0⟩
private lemma aqQ(q:ℕ)(a:q=1\/q=2):
  uhe.ail 8001 dG WG 720334559 q (asA q) (dxp q) (m6b q)=true:=by
 rcases a with rfl|rfl<;>decide+kernel
lemma lZO{l m:I->K}{q:ℕ}(hq:q=1\/q=2)
  (f:Model l m q)(height:mixed q f.F<=40*q)(EV:599280<=twiceCharge f)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<=wY)
  (wj: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (U: ∀ z∈S,A<=(Az z).card)
  (M: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=l i+z^q*m i)
  (W: ∀ z∈S,ufs l m (Az z)):
  S.card<=6140000000000000000*q:=by
 classical
 obtain⟨E,F,B,half,sE,sF,sB,cF,charge⟩:=
  select (uc1.exceptions f) (uld.avd f)
   (uc1.forced f) EV
 have wc (i:I)(b:i∈E):f.k i=2:=(Finset.mem_filter.mp (sE b)).2.1
 have wl (i:I)(b:i∈E):exceptional f i:=(Finset.mem_filter.mp (sE b)).2.2
 have R (i:I)(b:i∈F):f.k i=1/\exceptional f i:=by
  have p:=sF b
  change i∈Finset.univ.filter (fun j=>f.k j=1/\exceptional f j) at p
  exact(Finset.mem_filter.mp p).2
 have v (i:I)(b:i∈B):f.k i=3:=(Finset.mem_filter.mp (sB b)).2
 have wk (i:I)(b:i∈B):exceptional f i:=uqz f i (v i b)
 have ef:Disjoint E F:=Finset.disjoint_left.mpr fun i e h=>
  (by decide:(2:ℕ)≠1) ((wc i e).symm.trans (R i h).1)
 have eb:Disjoint E B:=Finset.disjoint_left.mpr fun i e h=>
  (by decide:(2:ℕ)≠3) ((wc i e).symm.trans (v i h))
 have fb:Disjoint F B:=Finset.disjoint_left.mpr fun i e h=>
  (by decide:(1:ℕ)≠3) ((R i e).1.symm.trans (v i h))
 let a:=E∪F
 have T (i:I)(b:i∈a):exceptional f i:=
  (Finset.mem_union.mp b).elim (wl i) (fun h=>(R i h).2)
 choose tail tdegree tlead tform twitness using fun i:a=>fuq f i.1 (T i.1 i.2)
 let t (i:I):Polynomial K[X]:=if h:i∈a then tail ⟨i,h⟩ else 1
 have u (i:I)(h:i∈a):t i=tail ⟨i,h⟩:=dite_eq_left h
 have tn (i:I)(b:i∈a):t i≠0:=by
  rw[u i b]
  apply leadingCoeff_ne_zero.mp
  rw[tlead ⟨i,b⟩]
  exact leading_ne f i (T i b)
 have tb (i:I)(b:i∈a):aGo (t i) (a5q E i) (40*q):=by
  rw[u i b]
  refine⟨?_,u1F f i height (T i b) _ (tform ⟨i,b⟩)⟩
  by_cases e:i∈E
  ·simpa [a5q,e,wc i e] using tdegree ⟨i,b⟩
  ·have ff:i∈F:=(Finset.mem_union.mp b).resolve_left e
   simpa [a5q,e,(R i ff).1] using tdegree ⟨i,b⟩
 have J:q*dG<=asA q:=Nat.mul_le_mul_left q (by decide:dG<=269403618) |>.trans_eq (Nat.mul_comm q 269403618)
 have wd (i:I)(_:i∈a):mG+(a5q E i+1)*aAV E i<=dG:=by
  unfold a5q aAV
  split_ifs<;>decide
 have x (i:I)(_:i∈a):40*q*aAV E i<=asA q-q*mG:=by
  unfold aAV
  rcases hq with rfl|rfl<;>split_ifs<;>decide+kernel
 have wm:=dimension ahk.ahW q hq E F B ef eb fb half cF charge
 obtain⟨G,Gn,Gd,Gz,Gspace,Gwt,Gord,Gjet⟩:=
  interpolate BinaryIRSProfile.domain (linePow l m q)
   (ubx.ugF _ _ _) (primary E F B) a t
   (a5q E) (aAV E) tn tb (by decide:1048575*dG<=WG) J mG
   (fun i b=>by unfold primary;rw[if_pos (show i∈E∪F from b)];omega) wd x wm
 let s:=a∪B
 let D:=s.biUnion fun i=>S.filter fun z=>(leading f i).eval z=0
 let r:=S\D
 have w:D.card<=599280*(40*q):=by
  have wi (i:I)(b:i∈s):exceptional f i:=
   (Finset.mem_union.mp b).elim (T i) (wk i)
  have y:=hSd f height s wi S
  have c:=(Finset.card_union_le a B).trans (Nat.add_le_add_right (Finset.card_union_le E F) _)
  have d:s.card<=599280:=c.trans (by rcases charge with h | ⟨he,hh,hb⟩<;>omega)
  exact y.trans (Nat.mul_le_mul_right _ d)
 have g {z:K}(h:z∈r):z∈S:=(Finset.mem_sdiff.mp h).1
 have V (z:K)(h:z∈r)(i:I)(b:i∈s):(leading f i).eval z≠0:=by
  intro o
  exact(Finset.mem_sdiff.mp h).2 (Finset.mem_biUnion.mpr ⟨i,b,Finset.mem_filter.mpr ⟨g h,o⟩⟩)
 have wa (z:K)(o:z∈S)(i:I):
   i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow l m q i).eval z:=by
  rw[udz]
  exact M z o i
 have L:2404*299640<=(∑ i∈a,aAV E i)+7212*B.card:=by
  change 2404*299640<=(∑ i∈E∪F,aAV E i)+7212*B.card
  rw[Finset.sum_union ef]
  have ee:(∑ i∈E,aAV E i)=2404*E.card:=by
   rw[show 2404*E.card=∑ _i∈E,2404 by simp[nsmul_eq_mul,Nat.mul_comm]]
   exact Finset.sum_congr rfl fun i h=>by simp[aAV,h]
  have ff:(∑ i∈F,aAV E i)=1202*F.card:=by
   rw[show 1202*F.card=∑ _i∈F,1202 by simp[nsmul_eq_mul,Nat.mul_comm]]
   apply Finset.sum_congr rfl
   intro i b
   have n:i∉E:=fun h=>Finset.disjoint_left.mp ef h b
   simp[aAV,n]
  rw[ee,ff]
  clear*-charge cF
  rcases charge with h | ⟨he,hh,hb⟩<;>omega
 have wb (z:K)(o:z∈r):BCHKSSubstitutionVanish.triEval G z (P z)=0:=by
  have we:B⊆Az z:=by
   intro i b
   apply(wa z (g o) i).mpr
   rw[udz]
   exact ura f i (v i b) z (V z o i (Finset.mem_union_right _ b))
    (P z) (wj z (g o))
  have wh (i:I)(b:i∈a)(no:i∉Az z):
    ((t i).map (evalRingHom z)).eval ((P z).eval (BinaryIRSProfile.domain i)-(linePow l m q i).eval z)=0:=by
   rw[u i b,udz]
   rcases(twitness ⟨i,b⟩ z (V z o i (Finset.mem_union_left _ b))).2 (P z) (wj z (g o)) with H|W
   ·exact False.elim (no ((wa z (g o) i).mpr (by rw[udz];exact H)))
   ·exact W
  have wg:WG< mG*(Az z).card+(∑ i∈a,aAV E i)+7212*B.card:=by
   have n:A<=(Az z).card:=U z (g o)
   rw[add_assoc]
   exact(by decide:WG< mG*A+2404*299640).trans_le
    (Nat.add_le_add (Nat.mul_le_mul_left mG n) L)
  exact capture BinaryIRSProfile.domain (linePow l m q) G z (P z)
   mG 7212 WG (Az z) a B we t (aAV E)
   (fun i b=>(wa z (g o) i).mp b) Gord Gjet wh (Gspace z (P z) (deg z (g o))) wg
 have O (z:K)(o:z∈r):
   (Fe.Gl.tG G wY:ℤ)-
    (∑ i∈Az z,(Fa.Da G (BinaryIRSProfile.domain i) (linePow l m q i):ℤ))+
    2*(8001:ℤ)*((Az z).card-1476421)<=720334559:=by
  have Q (i:I)(_:i∈Az z):(16002:ℤ)<=(Fa.Da G (BinaryIRSProfile.domain i) (linePow l m q i):ℤ):=by
   have h1:mG<=primary E F B i:=by unfold primary;omega
   have h2:=(Fa.aOZ Gn (BinaryIRSProfile.domain i) (linePow l m q i) (primary E F B i)).mp (Gord i)
   exact_mod_cast h1.trans h2
  have wf:(Az z).card*(16002:ℤ)<=∑ i∈Az z,(Fa.Da G (BinaryIRSProfile.domain i) (linePow l m q i):ℤ):=by
   calc
    (Az z).card*(16002:ℤ)=∑ _i∈Az z,(16002:ℤ):=by simp
    _<=_:=Finset.sum_le_sum Q
  have wn:(Fe.Gl.tG G wY:ℤ)<=(24346023401:ℤ):=by exact_mod_cast Gwt
  linarith only[wf,wn]
 have N:S⊆r∪D:=by
  intro z o
  by_cases hb:z∈D
  ·exact Finset.mem_union_right _ hb
  ·exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨o,hb⟩)
 have wo:=flt.hOZ l m 8001 dG (asA q) WG 720334559 q
  (dxp q) (m6b q) hq (aqQ q hq) G Gn Gwt Gd Gz r P Az
  (fun z o=>deg z (g o)) wb (fun z o=>U z (g o))
  (fun z o=>M z (g o)) (fun z o=>W z (g o)) O
 have C:r.card<=dxp q:=by exact_mod_cast wo
 have y:=(Finset.card_le_card N).trans
  ((Finset.card_union_le _ _).trans (Nat.add_le_add C w))
 unfold dxp at y
 omega
lemma lY3{a b:I->K}{q:ℕ}(j:q=1\/q=2)
  (f:Model a b q)(height:mixed q f.F<=40*q)
  (S:Finset K)(P:K->K[X])(Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<=wY)
  (h: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (e: ∀ z∈S,A<=(Az z).card)
  (c: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=a i+z^q*b i)
  (g: ∀ z∈S,ufs a b (Az z)):
  S.card<=6140000000000000000*q\/twiceCharge f<=599279:=by
 by_cases d:599280<=twiceCharge f
 ·exact Or.inl (lZO j f height d S P Az deg h e c g)
 ·exact Or.inr (by omega)
