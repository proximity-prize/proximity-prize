import ProximityPrize.SubmissionBinaryLower.Hybrid68Main
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
import ProximityPrize.SubmissionBinaryLower.ExteriorLocator6407
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxReflectBox51
import Mathlib.Algebra.BigOperators.Option
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.flZ
open Polynomial ubi ubw ucq
open uck uf8 ucz ucK DG
open LA flY uf4 lK
open und ujb ut1 Fa
open scoped BigOperators Classical
set_option maxHeartbeats 3000000
variable {K:Type} [Field K] [CharP K 2] {I:Type*} [Fintype I] [DecidableEq I]
end ProximityPrize.SubmissionBinaryLower.flZ
section
namespace ProximityPrize.SubmissionBinaryLower.umc
open Polynomial ubi ubw ucq ucK
open Fe.Gl Fa BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 2000000
variable {K I:Type*} [Field K] [CharP K 2] [DecidableEq I]
local notation "Tri" => BiPoly (Polynomial K)
noncomputable def alk (x:K):Tri:=C (Polynomial.X-C (C x))
noncomputable def amW (x:I ↪ K) (S:Finset I) (b:ℕ):Tri:= ∏ i∈S,(alk (x i))^(2*b)
lemma b0o (x:K):alk x≠0:=C_ne_zero.mpr (X_sub_C_ne_zero _)
lemma bnv (x:I ↪ K) (S:Finset I) (b:ℕ):amW x S b≠0:=
 Finset.prod_ne_zero_iff.mpr fun i _=>pow_ne_zero _ (b0o (x i))
lemma a2h (x:I ↪ K) (S:Finset I) (b:ℕ) (p:Tri) (e:p≠0)
  (d:∀ i∈S,alk (x i)^(2*b)∣p):
  ∃ q:Tri,q≠0/\p=amW x S b*q:=by
 have h:amW x S b∣p:=by
  apply Finset.prod_dvd_of_coprime
  ·intro i _ j _ a
   have f:IsUnit (x i-x j):=(sub_ne_zero.mpr (x.injective.ne a)).isUnit
   have c:IsUnit (C (x i)-C (x j)):=by rw[<-map_sub];exact f.map C
   exact((isCoprime_X_sub_C_of_isUnit_sub c).map C).pow
  ·exact d
 obtain⟨q,eq⟩:=h
 exact⟨q,fun g=>e (by rw[eq,g,mul_zero]),eq⟩
lemma esW (w:ℕ) (p:(Polynomial K)[X]) (a:p≠0):
  tG (C p) w=p.natDegree:=by
 unfold tG
 rw[support_C a]
 simp
private lemma fPn (w:ℕ):tG (1:Tri) w=0:=by
 rw[show (1:Tri)=C (1:(Polynomial K)[X]) by simp,esW _ _ one_ne_zero,natDegree_one]
lemma mfI (x:K) (w:ℕ):tG (alk x) w=1:=by
 unfold alk;rw[esW _ _ (X_sub_C_ne_zero _),natDegree_X_sub_C]
lemma b9V (x:I ↪ K) (S:Finset I) (b w:ℕ):
  tG (amW x S b) w=2*b*S.card:=by
 classical
 induction S using Finset.induction_on with
 | empty=>simp[amW,fPn]
 | insert i S hi ih=>
  rw[Finset.card_insert_of_notMem hi,Nat.mul_add,Nat.mul_one]
  change tG (∏ j∈insert i S,alk (x j)^(2*b)) w=_
  rw[Finset.prod_insert hi]
  change tG (alk (x i)^(2*b)*amW x S b) w=_
  rw[uwM _ _ _ (pow_ne_zero _ (b0o _)) (bnv x S b)]
  have a (n:ℕ):tG (alk (x i)^n) w=n:=by
   induction n with
   | zero=>simp[fPn]
   | succ n h=>rw[pow_succ,uwM _ _ _ (pow_ne_zero _ (b0o _)) (b0o _),h,mfI]
  rw[a];change 2*b+tG (amW x S b) w=_
  rw[ih,add_comm]
lemma lNG (x z:K) (P:K[X]):BCHKSSubstitutionVanish.triEval (alk x) z P=Polynomial.X-C x:=by
 rw[<-uiw.dqN]
 simp[alk,uiw.bOt]
lemma b0l (x:I ↪ K) (S:Finset I) (b:ℕ) (z:K) (P:K[X]):
  BCHKSSubstitutionVanish.triEval (amW x S b) z P≠0:=by
 rw[<-uiw.dqN]
 simp only[amW,map_prod,map_pow]
 exact Finset.prod_ne_zero_iff.mpr (fun i _=>pow_ne_zero _ (by
  rw[uiw.dqN,lNG];exact X_sub_C_ne_zero _))
lemma u8K (p l r:Tri) (h:p≠0) (d:p=l*r) (H:ℕ)
  (c:∀ j a,((p.coeff j).coeff a).natDegree<=H):
  ∀ j a,((r.coeff j).coeff a).natDegree<=H:=by
 have n:l≠0:=fun b=>h (by rw[d,b,zero_mul])
 have o:r≠0:=fun b=>h (by rw[d,b,mul_zero])
 have m:mixed 0 (C p)<=H:=by
  rw[ujW];intro k j a f
  by_cases b:k=0
  ·subst k;simpa using c j a
  ·simp[coeff_C,b] at f
 have g:mixed 0 (C p)=mixed 0 (C l:ContactPoly (Polynomial K))+mixed 0 (C r):=by
  rw[d,map_mul,bOI 0 (C_ne_zero.mpr n) (C_ne_zero.mpr o)]
 have e:mixed 0 (C r)<=H:=by omega
 intro j a;by_cases b:(r.coeff j).coeff a=0
 ·simp[b]
 ·have f:(((C r:ContactPoly (Polynomial K)).coeff 0).coeff j).coeff a≠0:=by simpa using b
  simpa using (ujW 0 H (C r)).mp e 0 j a f
end ProximityPrize.SubmissionBinaryLower.umc
end
section
namespace ProximityPrize.SubmissionBinaryLower.up3
open Polynomial ubi ucq umc Fa
open scoped Classical
set_option maxHeartbeats 1500000
variable {K I:Type*} [Field K] [CharP K 2] [DecidableEq I]
lemma iFN (a x:K) (y:K[X]):Da (alk a) x y<=(if a=x then 1 else 0):=by
 by_cases h:a=x
 ·subst a;rw[if_pos rfl]
  by_contra c
  have b:=(aOZ (b0o x) x y 2).mpr (by omega) 1 0 (by decide)
  change (((uiq x y (alk x)).coeff 0).coeff 1)=0 at b
  have d:uiq x y (alk x)=C (Polynomial.X:Polynomial (Polynomial K)):=by
   unfold alk
   rw[map_sub,map_sub,egi,u7h,<-map_sub,add_sub_cancel_right]
  simp[d] at b
 ·rw[if_neg h]
  have f:GU (alk a) x≠0:=by
   have e:x-a≠0:=sub_ne_zero.mpr (Ne.symm h)
   simpa [alk,GU,<-map_sub] using e
  exact(fs1 x y f).trans_eq (natDegree_C _)
lemma ord_le (x:I ↪ K) (S:Finset I) (b:ℕ) (i:I) (y:K[X]):
  Da (amW x S b) (x i) y<=if i∈S then 2*b else 0:=by
 classical
 induction S using Finset.induction_on with
 | empty=>
  have h:=dig (b0o (x i)) (x i) y 0
  simpa [amW,h] using le_of_eq h
 | insert j S hj ih=>
  have d:amW x (insert j S) b=alk (x j)^(2*b)*amW x S b:=by simp[amW,hj]
  rw[d,u7g (pow_ne_zero _ (b0o _)) (bnv x S b),dig (b0o _)]
  have h:=iFN (x j) (x i) y
  by_cases a:j=i
  ·subst j
   simp only[ite_true] at h
   simp only[hj,ite_false] at ih
   rw[if_pos (Finset.mem_insert_self _ _)]
   have e:=Nat.mul_le_mul_left (2*b) h
   omega
  ·have c:=x.injective.ne a
   rw[if_neg c] at h
   rw[show Da (alk (x j)) (x i) y=0 by omega,Nat.mul_zero,Nat.zero_add]
   simpa [Finset.mem_insert,Ne.symm a] using ih
lemma cpG (x:I ↪ K) (S:Finset I) (b:ℕ) (i:I) (y:K[X])
  (p r:BiPoly (Polynomial K)) (c:r≠0) (a:p=amW x S b*r):
  Da p (x i) y<=(if i∈S then 2*b else 0)+Da r (x i) y:=by
 rw[a,u7g (bnv x S b) c]
 exact Nat.add_le_add_right (ord_le x S b i y) _
end ProximityPrize.SubmissionBinaryLower.up3
end
namespace ProximityPrize.SubmissionBinaryLower.ucU
open Polynomial ubi Fa Fe.Gl
open flZ umc up3
open scoped BigOperators Classical
set_option maxHeartbeats 1600000
variable {K:Type} [Field K] [CharP K 2] {I:Type*} [DecidableEq I] [Fintype I]
def charge (k:ℕ):ℤ:=2*(min k 3:ℕ)-1
end ProximityPrize.SubmissionBinaryLower.ucU
section
namespace ProximityPrize.SubmissionBinaryLower.blQ
open Polynomial ubi ubw ucq ucU
open ucz uck ucK uf8
open lK urK BCHKSSubstitutionVanish Fa Fe.Gl
open scoped BigOperators
set_option maxHeartbeats 2000000
def mult (m d k:ℕ):=(m-d)+(3-min k 3)*d
lemma DJ (m d k:ℕ) (a:d<=m):
  2*(mult m d k:ℤ)+(d:ℤ)*charge k=2*(m:ℤ)+3*d:=by
 have h:min k 3<=3:=Nat.min_le_right _ _
 unfold mult charge
 push_cast [Nat.cast_sub a,Nat.cast_sub h]
 ring
lemma fQ4 {I:Type*} (S:Finset I) (k:I->ℕ) (m d A W:ℕ) (a l:ℤ)
  (j:d<=m) (f:A<=S.card) (h:l<=a-∑ i∈S,charge (k i))
  (b:(W:ℤ)<(2*(m:ℤ)+3*d)*A-d*(a-l)):
  (W:ℤ)+2*(m-d:ℕ)*((S.card:ℤ)-A)<∑ i∈S,(2*(mult m d (k i):ℤ)):=by
 have e:=Finset.sum_congr (s₁:=S) rfl (fun i _=>DJ m d (k i) j)
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at e
 have g:(0:ℤ)<=d:=by positivity
 have c:(0:ℤ)<=(S.card:ℤ)-A:=sub_nonneg.mpr (by exact_mod_cast f)
 rw[Nat.cast_sub j]
 rw[<-Finset.mul_sum]
 nlinarith only[e,b,mul_le_mul_of_nonneg_left h g,mul_nonneg g c]
lemma residual {I:Type*} (S:Finset I) (k:I->ℕ) (m d s A W:ℕ) (a g j:ℤ)
  (l:d<=m) (f:A<=S.card) (n:g<=a-∑ i∈S,charge (k i))
  (o:a-∑ i∈S,charge (k i)<=j)
  (c:(W:ℤ)<(2*(m:ℤ)+3*d)*A-d*(a-g)) (L:I->ℤ)
  (h:∀ i∈S,2*(mult m d (k i):ℤ)+(s:ℤ)*charge (k i)<=L i):
  (W:ℤ)+s*a-(∑ i∈S,L i)+2*(m-d:ℕ)*((S.card:ℤ)-A)<=s*j:=by
 have e:=fQ4 S k m d A W a g l f n c
 have b:=Finset.sum_le_sum h
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at b e
 nlinarith only[b,e,mul_le_mul_of_nonneg_left o (Int.natCast_nonneg s)]
lemma mlh {K I:Type*} [Field K] (x:I ↪ K)
  (S:Finset I) (k:I->ℕ) (m d A W:ℕ) (a o:ℤ)
  (q:d<=m) (c:A<=S.card) (t:o<=a-∑ i∈S,charge (k i))
  (b:(W:ℤ)<(2*(m:ℤ)+3*d)*A-d*(a-o)) (p:K[X])
  (deg:p.natDegree<=W) (l:∀ i∈S,((Polynomial.X:K[X])-C (x i))^(2*mult m d (k i))∣p):p=0:=by
 classical
 have g:(∏ i∈S,((Polynomial.X:K[X])-C (x i))^(2*mult m d (k i)))∣p:=by
  apply Finset.prod_dvd_of_coprime
  ·intro i _ j _ n
   apply IsCoprime.pow
   exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
    (sub_ne_zero.mpr (fun r=>n (x.injective r))))
  ·exact l
 by_contra u
 have h:=(natDegree_le_of_dvd g u).trans deg
 rw[natDegree_prod _ _ (fun i _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at h
 simp only[natDegree_pow,natDegree_X_sub_C,mul_one] at h
 have f:=fQ4 S k m d A W a o q c t b
 have e:(0:ℤ)<=(S.card:ℤ)-A:=sub_nonneg.mpr (by exact_mod_cast c)
 have s:(∑ i∈S,2*(mult m d (k i):ℤ))<=W:=by exact_mod_cast h
 nlinarith only[s,f,mul_nonneg (Int.natCast_nonneg (m-d)) e]
end ProximityPrize.SubmissionBinaryLower.blQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.blQ
open Polynomial ubi ubw ucq ucU
open ucz uck ucK uf8
open lK urK BCHKSSubstitutionVanish Fa Fe.Gl
open scoped BigOperators
set_option maxHeartbeats 2200000
lemma hRi {K:Type} [Field K] [CharP K 2] {I:Type*} [Fintype I]
  {w W WF s q H T m d A:ℕ} (hw:1< w) (hs:1<=s) (height:H<=T) (hd:d<=m)
  (x:I ↪ K) (y:I->K[X]) (hy:∀ i,(y i).natDegree<=q) (k:I->ℕ)
  (E:KerDIdx w WF 1->K[X]) (F:ContactPoly (Polynomial K))
  (f:F=∑ e,cC (E e)*ucS e.1) (r:wdeg w F=WF)
  (hF:mixed q F=H) (sl:F.natDegree=1) (we:contactDeriv F=0)
  (O:Irreducible F) (Q:Irreducible (adY F))
  (wa:∀ i,twOrdGE (localized (x i) (y i) E) (k i))
  (g:∀ i,∃ a b,a+b=k i/\acO (localized (x i) (y i) E) a b≠0)
  (M:q*(W/(w-1))<=T-H+1)
  (t:∀ i,q*(s+2*mult m d (k i))<=T-H+1)
  (c:(∑ i,(acu (mult m d (k i)) s q T-acu (mult m d (k i)-k i) (s-1) q (T-H))) <
   agu w W s q T-agu w (W-WF) (s-1) q (T-H))
  (a lo hi:ℤ) (B:(W:ℤ)<(2*(m:ℤ)+3*d)*A-d*(a-lo)):
  ∃ G:ContactPoly (Polynomial K),let R:=resultant F G 1 s
   R≠0/\wdeg w G<=W/\mixed q G<=T /\
   (∀ i,2*(mult m d (k i):ℤ)+(s:ℤ)*charge (k i)<=Da R (x i) (y i)) /\
   ∀ (z:K) (P:K[X]) (S:Finset I),P.natDegree<=w->A<=S.card ->
    (∀ i∈S,P.eval (x i)=(y i).eval z)->evalContact (ubu F z) P=0 ->
    lo<=a-∑ i∈S,charge (k i)->a-∑ i∈S,charge (k i)<=hi ->
    triEval R z P=0 /\
    (W:ℤ)+s*a-(∑ i∈S,(Da R (x i) (y i):ℤ))+2*(m-d:ℕ)*((S.card:ℤ)-A)<=s*hi:=by
 classical
 let p i:=mult m d (k i)
 have wf i:=u7k (p i) s q T ((t i).trans (by omega:T-H+1<=T+1))
 have U i:=u7k (p i-k i) (s-1) q (T-H)
  ((Nat.mul_le_mul_left q (by dsimp[p];omega:s-1+2*(p i-k i)<=s+2*mult m d (k i))).trans (t i))
 have N:=u25 w W s q T hw (by omega)
 have J:=u25 w (W-WF) (s-1) q (T-H) hw
  ((Nat.mul_le_mul_left q (Nat.div_le_div_right (Nat.sub_le W WF))).trans M)
 have wc:(∑ i,Fintype.card (FC (p i) s q T))+
   Fintype.card (aCU w (W-WF) (s-1) q (T-H)) <
   Fintype.card (aCU w W s q T)+(∑ i,Fintype.card (FC (p i-k i) (s-1) q (T-H))):=by
  change (∑ i,(acu (p i) s q T-acu (p i-k i) (s-1) q (T-H)))<_ at c
  simp_rw[<-wf,<-U] at c
  rw[<-N,<-J,Finset.sum_sub_distrib] at c
  apply Int.ofNat_lt.mp
  push_cast
  omega
 obtain⟨u,v,_,_,proper,primary,_,gS,gW,gT⟩:=dgW.interpolate
  (β:=Fin 0) (ε:=Fin 0) (by omega:0< w) hs height p k x y hy E F f hF.le O
  (by omega:0< F.natDegree) we Q wa g 0 (fun z _=>funext fun j=>Fin.elim0 j)
  (by simpa only[r,hF,sl,Fintype.card_fin,add_zero] using wc)
 rw[sl] at proper
 let G:=source q T u
 let R:=resultant F G 1 s
 have wd:F.coeff 1≠0:=by rw[<-sl,coeff_natDegree];exact leadingCoeff_ne_zero.mpr O.ne_zero
 have n i:2*(p i:ℤ)+(s:ℤ)*charge (k i)<=(Da R (x i) (y i):ℤ):=by
  have h:=l0t (by omega:0< w) hs (x i) (y i) E (decode (width q T) u)
   (decode (alw q (T-H)) (v i)) (f ▸ wd) (wa i) (primary i) (f ▸ proper)
  have hc:charge (k i)<=2*(k i:ℤ)-1:=by unfold charge;omega
  change _<=(Da (resultant F G 1 s) (x i) (y i):ℤ)
  rw[f]
  dsimp only at h
  change _<=(Da (resultant (∑ e,cC (E e)*ucS e.1) (source q T u) 1 s) (x i) (y i):ℤ) at h ⊢
  linarith only[h,mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg s)]
 refine⟨G,proper,gW,gT,n,?_⟩
 intro z P S wb l C V o L
 have D:=uy6 w W (by omega) (ubu G z) P wb (uzR w W G gW z)
 have zero:=mlh x S k m d A W a lo hd l o B _ D (fun i wg=>
  al6 (x i) (y i) z P E (decode (width q T) u) _ _ (primary i) (f ▸ V) (C i wg))
 exact⟨uxP F G 1 s sl.le gS (by omega) z P V zero,
  residual S k m d s A W a lo hi hd l o L B _ (fun i _=>n i)⟩
end ProximityPrize.SubmissionBinaryLower.blQ
end
namespace ProximityPrize.SubmissionBinaryLower.Hv
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl NQ lY lY.kA
open VE
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
noncomputable def brW {D:kA} (S:pX D):Finset I:=
 Finset.univ.filter S.arQ
lemma hEi {D:kA} (S:pX D):
  S.R.natDegree+S.Q2.natDegree<=2*D.W_F-5*wY+1:=by
 have l:=D.hWF_lo
 by_cases c:S.R=0
 ·have e:=S.fwE
  rw[c,natDegree_zero]
  omega
 have b:=S.l4I
 have j:=S.l4J
 have h:=S.l4H
 have g:S.R^2*S.Q2.comp (X^2)=(S.R*S.M20.comp (X^2))^2+
   (S.R*S.M21.comp (X^2))*(S.R*S.M10.comp (X^2)):=by
  simp only[pX.Q2,add_comp,mul_comp,pow_comp]
  ring
 have d:=natDegree_pow_le_of_le 2 b
 have f:((S.R*S.M21.comp (X^2))*(S.R*S.M10.comp (X^2))).natDegree<=2*(2*D.W_F-5*wY+1):=
  natDegree_mul_le.trans (by omega)
 have a:(S.R^2*S.Q2.comp (X^2)).natDegree<=2*(2*D.W_F-5*wY+1):=by
  rw[g]
  exact(natDegree_add_le _ _).trans (max_le d f)
 have k:S.Q2.comp (X^2)≠0:=fun z=>S.ut9 ((uhb _).mp z)
 rw[natDegree_mul (pow_ne_zero _ c) k,natDegree_pow,ujX] at a
 omega
lemma uvu {D:kA} (S:pX D) {i:I}
  (a:i∈brW S):
  S.R.eval (BinaryIRSProfile.domain i)=
   (S.p.comp (X^2)).eval (BinaryIRSProfile.domain i)*D.y i:=by
 have h:S.arQ i:=(Finset.mem_filter.mp a).2
 unfold pX.arQ pX.aUT at h
 rw[eval_comp,eval_pow,eval_X]
 have e:=CharTwo.add_self_eq_zero (S.p.eval (BinaryIRSProfile.domain i^2)*D.y i)
 linear_combination h-e
end ProximityPrize.SubmissionBinaryLower.Hv
namespace ProximityPrize.SubmissionBinaryLower.Ew
section
open Polynomial ubi ubw NQ ucq Fa
open ueP (bmF)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl lY
open udD (cLiftZ uz7)
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
private lemma lZ9 {w W s:ℕ} (x y:K) (a:KerDIdx w W s->K):
  bmF Polynomial.C (∑ e,locC (a e)*udF x y e.val)=
   ∑ e,locC (C (a e))*udF (C x) (C y) e.val:=by
 rw[map_sum]
 apply Finset.sum_congr rfl
 intro e _
 simp[bmF,udF,locC,ags,aee,adW,localU,
  Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X]
private lemma l0a {w W s m:ℕ} (x y:K) (a:KerDIdx w W s->K)
  (h:twOrdGE (∑ e,locC (a e)*udF x y e.val) m):
  twOrdGE (∑ e,locC (C (a e))*udF (C x) (C y) e.val) m:=by
 rw[<-lZ9]
 intro i j b
 unfold acO at *
 simp only[bmF,coe_mapRingHom,coeff_map]
 have e:=h i j b
 unfold acO at e
 rw[e,Polynomial.map_zero]
lemma ftS {R S:Type*} [CommRing R] [CommRing S]
  (ι:R→+*S) (x y:R) (p:BiPoly R):
  (tU x y p).map (mapRingHom ι)=tU (ι x) (ι y) (p.map (mapRingHom ι)):=by
 unfold tU
 rw[Polynomial.map_comp,Polynomial.map_map,Polynomial.map_map,Polynomial.map_add,
  Polynomial.map_C,Polynomial.map_X,coe_mapRingHom,Polynomial.map_C]
 have a:(mapRingHom ι).comp (compRingHom (C x+X))=
   (compRingHom (C (ι x)+X)).comp (mapRingHom ι):=by
  apply RingHom.ext
  intro q
  change (q.comp (C x+X)).map ι=(q.map ι).comp (C (ι x)+X)
  rw[Polynomial.map_comp,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X]
 rw[a]
private lemma hy5 (p:BiPoly K) (x y:K):
  ad8 (p.map (mapRingHom Polynomial.C)) x (C y)=
   (tU x y p).map (mapRingHom Polynomial.C):=by
 rw[ftS,<-u0S]
 unfold uiq tU
 simp only[RingHom.comp_apply,coe_mapRingHom,coe_compRingHom]
 rw[Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
 simp only[coe_compRingHom,C_comp,add_comm]
lemma hHO (D:kA) (i:I):
  Oi (aim (tU (BinaryIRSProfile.domain i) (D.y i) D.f0)
   (tU (BinaryIRSProfile.domain i) (D.y i) D.f1)) (2*D.k i+1):=by
 let x:=BinaryIRSProfile.domain i
 let y:=D.y i
 let f (e:KerDIdx wY D.W_F 1):=C (D.f_coord e)
 have d:=l0a x y D.f_coord (D.hvan i)
 have q:=hFg (k:=D.k i) D.aJU x (C y) f d
 have c:(∑ e,cC (f e)*ucS e.val)=cLiftZ D.F:=by
  unfold kA.F
  exact(uz7 D.f_coord).symm
 rw[c] at q
 dsimp only at q
 have f0:((cLiftZ D.F).coeff 0)=D.f0.map (mapRingHom Polynomial.C):=by
  unfold cLiftZ kA.f0
  simp only[coeff_map,coe_mapRingHom]
 have f1:((cLiftZ D.F).coeff 1)=D.f1.map (mapRingHom Polynomial.C):=by
  unfold cLiftZ kA.f1
  simp only[coeff_map,coe_mapRingHom]
 rw[f0,f1,hy5,hy5] at q
 let p:=aim (tU x y D.f0) (tU x y D.f1)
 have e:p.map (mapRingHom (Polynomial.C:K→+*K[X]))=
   X*((tU x y D.f1).map (mapRingHom Polynomial.C))+
    C (X:(Polynomial K)[X])*((tU x y D.f0).map (mapRingHom Polynomial.C)):=by
  simp[p,aim,Polynomial.map_add,Polynomial.map_C,Polynomial.map_mul,Polynomial.map_X,add_comm]
 intro a b g
 have h:=q a b (by simpa using g)
 rw[<-e,coeff_map,Polynomial.coe_mapRingHom,coeff_map] at h
 exact C_injective (h.trans C_0.symm)
lemma lsi (D:kA) (i:I) (a:D.k i=2):
  Oi (aim (tU (BinaryIRSProfile.domain i) (D.y i) D.f0)
   (tU (BinaryIRSProfile.domain i) (D.y i) D.f1)) 5:=by
 simpa only[a,show (2*2+1:ℕ)=5 by decide] using hHO D i
lemma uo8 {R:Type*} [CommRing R] (p:BiPoly R) (x y:R):
  (tU x y p).natDegree=p.natDegree:=by
 let f:R[X]→+*R[X]:=compRingHom (C x+X)
 have injective:Function.Injective f:=by
  have e:(⇑f:R[X]->R[X])=taylor x:=by
   funext p
   simp[f,taylor_apply,add_comm]
  rw[e]
  exact(taylorEquiv x).injective
 change ((p.map f).comp (C (C y)+X)).natDegree=p.natDegree
 rw[add_comm]
 exact(natDegree_taylor (p.map f) (C y)).trans (natDegree_map_eq_of_injective injective _)
lemma djO {R:Type*} [CommRing R] (f g:BiPoly R)
  (x y:R) (m n:ℕ) (c:f.natDegree=m) (d:g.natDegree<=n):
  resultant (tU x y f) (tU x y g) m n=(resultant f g m n).comp (C x+X):=by
 let a:R[X]→+*R[X]:=compRingHom (C x+X)
 have b:Function.Injective a:=by
  have e:(⇑a:R[X]->R[X])=taylor x:=by
   funext p
   simp[a,taylor_apply,add_comm]
  rw[e]
  exact(taylorEquiv x).injective
 have e:=fl6.hSJ
  (f.map a) (g.map a) (C y) m n
  ((natDegree_map_eq_of_injective b _).trans c)
  ((natDegree_map_eq_of_injective b _).le.trans d)
 change resultant ((f.map a).comp (C (C y)+X)) ((g.map a).comp (C (C y)+X)) m n=_
 rw[show C (C y)+X=X+C (C y) by ring]
 change resultant (taylor (C y) (f.map a)) (taylor (C y) (g.map a)) m n=_
 rw[e,resultant_map_map]
 rfl
lemma l6c (D:kA) (i:I) (l:D.k i=2):
  (tU (BinaryIRSProfile.domain i) (D.y i) D.f1).map (evalRingHom 0)=
   monomial 4 ((D.gj 2).eval (BinaryIRSProfile.domain i)):=by
 set x:=BinaryIRSProfile.domain i
 set y:=D.y i
 let h:=tU x y D.f1
 have f (a b:ℕ) (lo:a+b<3):(h.coeff b).coeff a=0:=
  (D.unm i).2 a b (by rw[l];exact lo)
 have c:(h.coeff 4).eval 0=(D.gj 2).eval x:=by
  dsimp only[h]
  rw[D.u22,Fin.sum_univ_three]
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow]
  norm_num
  simp[kA.axF,kA.Bsh,kA.gj,eval_comp]
 have d:h.coeff 3=0:=by
  dsimp only[h]
  rw[D.u22,Fin.sum_univ_three]
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow]
  norm_num
 have m:h.natDegree<=4:=(uo8 _ _ _).le.trans D.uhq.le
 apply Polynomial.ext
 intro j
 rw[coeff_map]
 change (h.coeff j).eval 0=(monomial 4 ((D.gj 2).eval x)).coeff j
 by_cases n:j=4
 ·subst j
  simpa only[coeff_monomial_same] using c
 rw[coeff_monomial,Finsupp.single_apply,if_neg (Ne.symm n)]
 by_cases g:j<3
 ·rw[<-coeff_zero_eq_eval_zero,f 0 j (by omega)]
 by_cases e:j=3
 ·rw[e,d,eval_zero]
 ·rw[coeff_eq_zero_of_natDegree_lt (by omega),eval_zero]
lemma l7N {L:Type*} [Field L] [CharP L 2]
  (f h:BiPoly L) (x y a:L) (o:f.natDegree<=5) (l:h.natDegree=4) (c:a≠0)
  (m:Oi (tU x y h) 3)
  (n:Oi (aim (tU x y f) (tU x y h)) 5)
  (g:(tU x y h).map (evalRingHom 0)=monomial 4 a):
  let j:=tU x y f
  let d:=tU x y h
  ∃ V W:BiPoly L,
   Oi d 3/\Oi (aim j d) 5/\¬Oi (aim j d) 6 /\
   afW d=C (X:L[X])^3*V/\afW (aim j d)=C (X:L[X])^5*W /\
   (X:L[X])^11*resultant V W 4 5=(resultant f h 5 4).comp (C x+X):=by
 intro j d
 have b:=lsg j d a c g n
 obtain⟨V,hv⟩:=upL d 3 m
 obtain⟨W,hw⟩:=upL (aim j d) 5 n
 have e:d.natDegree=4:=(uo8 _ _ _).trans l
 refine⟨V,W,m,b.1,b.2,hv,hw,?_⟩
 have k:resultant h f 4 5=resultant f h 5 4:=by
  simpa only[show (-1:L[X])^(4*5:ℕ)=1 by norm_num,one_mul] using
   (resultant_comm h f 4 5)
 exact(mj8 j d V W e.le hv hw).trans
  ((djO h f x y 4 5 l o).trans
   (congrArg (fun q:L[X]=>q.comp (C x+X)) k))
end
section
open Polynomial ubi NQ
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
end
section
open Polynomial ubi
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type*} [Field K]
private noncomputable abbrev loc:K[X]→+* RatFunc K:=algebraMap _ _
private noncomputable abbrev a8e:RatFunc K:=loc (X:K[X])
private lemma i1B:(a8e:RatFunc K)≠0:=
 fun e=>X_ne_zero ((IsFractionRing.injective K[X] (RatFunc K)) (e.trans (map_zero _).symm))
noncomputable local instance:Invertible (a8e:RatFunc K):=invertibleOfNonzero i1B
private noncomputable def dxT:K[X]→+*RatFunc K:=
 eval₂RingHom (loc.comp Polynomial.C) (⅟(a8e:RatFunc K))
private lemma izE:(⅟(a8e:RatFunc K))≠0:=by
 intro h
 have e:=invOf_mul_self (a8e:RatFunc K)
 rw[h,zero_mul] at e
 exact zero_ne_one e
private lemma lLY (p:K[X]):
  p.eval₂ (loc.comp (Polynomial.C:K→+*K[X])) (a8e:RatFunc K)=loc p:=by
 have e:eval₂RingHom (loc.comp (Polynomial.C:K→+*K[X])) (a8e:RatFunc K)=loc:=by
  apply ringHom_ext<;>simp[a8e]
 exact DFunLike.congr_fun e p
private lemma hz8 (p:K[X]) (d:ℕ) (cap:p.natDegree<=d):
  loc (p.reflect d)=(a8e:RatFunc K)^d*dxT p:=by
 have a:(p.reflect d).natDegree<=d:=
  natDegree_reflect_le.trans (max_le le_rfl cap)
 have e:=eval₂_reflect_mul_pow (loc.comp (Polynomial.C:K→+*K[X])) (a8e:RatFunc K)
  d (p.reflect d) a
 rw[reflect_reflect,lLY] at e
 rw[<-e,mul_comm]
 rfl
private lemma bcE (n k:ℕ) (h:k<=n):
  (a8e:RatFunc K)^n*(⅟(a8e:RatFunc K))^k=(a8e:RatFunc K)^(n-k):=by
 conv_lhs=>rw[<-Nat.sub_add_cancel h,pow_add,mul_assoc,<-mul_pow,mul_invOf_self,one_pow,mul_one]
private lemma hNs (p:BiPoly K) (w W:ℕ) (b:amw w W p):
  (aya w W p).map loc=C ((a8e:RatFunc K)^W)*
   (p.map dxT).comp (C ((⅟(a8e:RatFunc K))^w)*X):=by
 apply Polynomial.ext
 intro j
 rw[coeff_map,usI,coeff_C_mul,comp_C_mul_X_coeff,coeff_map]
 by_cases z:p.coeff j=0
 ·simp[z,reflect_zero]
 have a:=b j z
 rw[hz8 _ _ (by omega),<-pow_mul]
 calc
  _=(a8e:RatFunc K)^W*(⅟(a8e:RatFunc K))^(w*j)*dxT (p.coeff j):=by
   rw[show w*j=j*w by ring,bcE _ _ (by omega)]
  _=_:=by ring
lemma efO (f h:BiPoly K) (w W H m n D:ℕ)
  (c:amw w W f) (d:amw w H h)
  (b:(resultant f h m n).natDegree<=D)
  (a:W*n+H*m=D+w*(m*n)):
  resultant (aya w W f) (aya w H h) m n=
   reflect D (resultant f h m n):=by
 apply IsFractionRing.injective K[X] (RatFunc K)
 rw[<-resultant_map_map,hNs f w W c,hNs h w H d,
  resultant_C_mul_left,resultant_C_mul_right,
  ehB _ _ m n _ (pow_ne_zero _ izE),
  resultant_map_map,hz8 _ _ b]
 simp only[<-pow_mul,<-mul_assoc,<-pow_add]
 rw[show w*m*n=w*(m*n) by ring,a,bcE _ _ (by omega)]
 simp only[Nat.add_sub_cancel]
end
section
open Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
local notation (priority:=high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
end
end ProximityPrize.SubmissionBinaryLower.Ew
section
namespace ProximityPrize.SubmissionBinaryLower.Ew
open Polynomial ubi NQ
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2] [Infinite L]
structure bOe (r:L[X]) (initial:ℕ) where
 entries:List (Event L)
 distinct:entries.Pairwise (fun x y=>x.1≠y.1)
 positive:∀ e∈entries,0< e.2
 nonemptyKey:∀ e∈entries,e.1≠[]
 spend:X^(initial+aOY entries)∣r
 weight_le:∀ j∈entries,j.2<=5
private lemma fvu (f h:BiPoly L):resultant h f 4 5=resultant f h 5 4:=by
 simpa only[show (-1:L[X])^(4*5:ℕ)=1 by norm_num,one_mul] using
  (resultant_comm h f 4 5)
private lemma hNZ (f h:BiPoly L) (a:resultant f h 5 4≠0):
  f≠0/\h≠0:=by
 constructor
 ·intro e
  apply a
  rw[e,resultant_zero_left]
  simp
 ·intro e
  apply a
  rw[e,resultant_zero_right]
  simp
lemma efG (w H:ℕ) (q:BiPoly L)
  (b:∃ j,(q.coeff j)≠0/\(q.coeff j).natDegree+j*w=H):
  residue (aya w H q)≠0:=by
 obtain⟨j,hj,e⟩:=b
 have c:j*w<=H:=by omega
 intro zero
 have a:=congrArg (fun p:L[X]=>p.coeff j) zero
 change ((aya w H q).map (evalRingHom 0)).coeff j=0 at a
 rw[coeff_map,usI] at a
 change (reflect (H-j*w) (q.coeff j)).eval 0=0 at a
 rw[<-coeff_zero_eq_eval_zero,coeff_reflect,revAt_le (by omega:0<=H-j*w),Nat.sub_zero,
  show H-j*w=(q.coeff j).natDegree by omega,coeff_natDegree] at a
 exact hj (leadingCoeff_eq_zero.mp a)
lemma lXL (B w W H D:ℕ) (f h:BiPoly L)
  (l:0< w) (d:W=H+(w-1)) (e:W*4+H*5=D+w*(5*4))
  (u:f.natDegree<=5) (v:h.natDegree<=4)
  (n:amw w W f) (m:amw w H h)
  (A:resultant f h 5 4≠0) (y:(resultant f h 5 4).natDegree<=D)
  (j:residue (aya w W f)≠0\/residue (aya w H h)≠0):
  ∃ E:bOe (reflect D (resultant f h 5 4)) 0,∀ P:L[X],
   P.natDegree<=w->h.eval P≠0->f.eval P=h.eval P*P.derivative ->
   H-(h.eval P).natDegree<=B ->
   aAQ E.entries (reflect w P)=H-(h.eval P).natDegree:=by
 let c:=aya w W f
 let a:=aya w H h
 have p:resultant a c 4 5=reflect D (resultant f h 5 4):=by
  rw[fvu]
  exact efO f h w W H 5 4 D n m y e
 have x:resultant c a 5 4≠0:=by
  rw[<-fvu,p]
  exact fun z=>A (reflect_eq_zero_iff.mp z)
 obtain⟨fne,hne⟩:=hNZ _ _ x
 obtain⟨E⟩:=egp B a c 4 5 (by decide) (by decide)
  ((uuZ w H h).trans v) ((uuZ w W f).trans u)
  hne fne j.symm
 refine⟨⟨E.events,E.distinct,E.positive,E.nonemptyKey,?_,by simpa using E.weightUpper⟩,?_⟩
 ·simpa only[zero_add,<-p] using E.spend
 ·intro P o s k b
  have r:a.eval (reflect w P)=reflect H (h.eval P):=ftj w H h P o m
  have g:a.eval (reflect w P)≠0:=by
   rw[r]
   exact fun z=>s (reflect_eq_zero_iff.mp z)
  have t:c.eval (reflect w P)=a.eval (reflect w P)*
    (C (w:L)*reflect w P+X*(reflect w P).derivative):=by
   unfold c a
   rw[d] at n ⊢
   exact lXK w H l f h P o n m k
  have q:ulg a c (reflect w P)=H-(h.eval P).natDegree:=by
   rw[fsj a c _ _ g t,r]
   exact uuo _ _ s (u7G _ _ _ _ o m)
  exact(E.aQc _ g (by rw[q];exact b)).trans q
lemma lO7 (B:ℕ) (f h:BiPoly L) (x y a:L)
  (J:f.natDegree<=5) (w:h.natDegree=4) (d:a≠0)
  (F:resultant f h 5 4≠0)
  (M:Oi (tU x y h) 3)
  (A:Oi (aim (tU x y f) (tU x y h)) 5)
  (g:residue (tU x y h)=monomial 4 a):
  ∃ E:bOe (taylor x (resultant f h 5 4)) 11,
   (∀ e∈E.entries,1< e.1.length)/\∀ P:L[X],
   h.eval P≠0->f.eval P=h.eval P*P.derivative->rootMultiplicity x (h.eval P)<=B ->
   aAQ E.entries (taylor x P)+ (if P.eval x=y then 3 else 0)=
    rootMultiplicity x (h.eval P):=by
 obtain⟨V,W,_,_,ex,dv,dw,det⟩:=l7N f h x y a J w d M A g
 have n:(X:L[X])^11*resultant V W 4 5=taylor x (resultant f h 5 4):=by
  simpa [taylor_apply,add_comm] using det
 have s:resultant W V 5 4≠0:=by
  intro z
  have t:resultant V W 4 5=0:=(fvu W V).trans z
  rw[t,mul_zero] at n
  exact F ((taylorEquiv x).injective (by simpa using n.symm))
 obtain⟨wn,vn⟩:=hNZ W V s
 have c (q:BiPoly L):(afW q).natDegree<=q.natDegree:=
  natDegree_le_iff_coeff_eq_zero.mpr fun j m=>by
   rw[aUF,coeff_eq_zero_of_natDegree_lt m,mul_zero]
 have vD:V.natDegree<=4:=by
  have N:=(c (tU x y h)).trans ((uo8 h x y).le.trans w.le)
  rw[dv,natDegree_mul (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero)) vn,natDegree_pow,natDegree_C,
   mul_zero,zero_add] at N
  exact N
 have wD:W.natDegree<=5:=by
  have S:(aim (tU x y f) (tU x y h)).natDegree<=5:=by
   unfold aim
   apply(natDegree_add_le _ _).trans
   apply max_le
   ·exact(natDegree_C_mul_le _ _).trans ((uo8 f x y).le.trans J)
   ·have t:=natDegree_mul_le (p:=(X:BiPoly L)) (q:=tU x y h)
    rw[natDegree_X,uo8,w] at t
    exact t
  have G:=(c _).trans S
  rw[dw,natDegree_mul (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero)) wn,natDegree_pow,natDegree_C,
   mul_zero,zero_add] at G
  exact G
 have wr:residue W≠0:=uxE _ _ _ A ex dw
 obtain⟨R⟩:=egp B V W 4 5 (by decide) (by decide) vD wD vn wn (Or.inr wr)
 let entries:=R.events.map (fun e=>(y::e.1,e.2))
 have r (e:Event L) (o:e∈entries):1< e.1.length:=by
  obtain⟨j,m,rfl⟩:=List.mem_map.mp o
  have D:=List.length_pos_iff.mpr (R.nonemptyKey _ m)
  simpa only[List.length_cons] using Nat.succ_lt_succ D
 refine⟨⟨entries,?_,?_,?_,?_,?_⟩,r,?_⟩
 ·apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun{a b} ne n=>ne (List.cons.inj n).2) R.distinct
 ·intro e o
  obtain⟨j,m,rfl⟩:=List.mem_map.mp o
  exact R.positive j m
 ·intro e o z
  have t:=r e o
  rw[z,List.length_nil] at t
  omega
 ·change X^(11+aOY entries)∣_
  have e:aOY entries=aOY R.events:=by simp[aOY,entries,List.map_map,Function.comp_def]
  rw[e,pow_add,<-n]
  exact mul_dvd_mul dvd_rfl R.spend
 ·intro j m
  obtain⟨e,hm,rfl⟩:=List.mem_map.mp m
  exact(R.weightUpper e hm).trans (by decide)
 ·intro P T l bd
  by_cases k:P.eval x=y
  ·obtain⟨U,sec,un,ord⟩:=mj9 f h V W P x y k l T M A dv dw
   have v:ulg V W U<=B:=by omega
   have i:taylor x P=C y+X*U:=by rw[sec];ring
   change aAQ entries (taylor x P)+_=_
   rw[hOK _ _ _ _ i,R.aQc _ un v,if_pos k]
   omega
  ·have Q:(taylor x P).eval 0≠y:=by simpa [taylor_eval] using k
   have e:aAQ entries (taylor x P)=0:=lKS _ _ _ Q
   rw[e,if_neg k,zero_add]
   symm
   apply rootMultiplicity_eq_zero
   intro u
   have O:=unu P h x y
   have H:=congrArg (eval 0) O
   rw[ute,g,eval_monomial,eval_sub,eval_C,taylor_eval,zero_add,taylor_eval,zero_add] at H
   rw[show (h.eval P).eval x=0 from u] at H
   exact(mul_ne_zero d (pow_ne_zero _ (sub_ne_zero.mpr k))) H
end ProximityPrize.SubmissionBinaryLower.Ew
end
section
namespace ProximityPrize.SubmissionBinaryLower.Ew
open Polynomial ubi NQ
open scoped Classical BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2]
lemma mLN (f h V W:BiPoly L) (b:h.natDegree<=4)
  (c:afW h=C (X:L[X])^5*V)
  (d:afW (aim f h)=C (X:L[X])^7*W):
  (X:L[X])^29*resultant V W 4 5=resultant h f 4 5:=by
 have r:resultant (afW h) (afW (aim f h)) 4 5=
   (X:L[X])^(4*5)*resultant h (aim f h) 4 5:=
  ehB h (aim f h) 4 5 X X_ne_zero
 rw[c,d,<-C_pow,<-C_pow,resultant_C_mul_left,resultant_C_mul_right,hHP f h b] at r
 simp only[<-pow_mul,<-mul_assoc,<-pow_add] at r
 have l:(7*4+5*5:ℕ)=24+29:=by decide
 have e:(4*5+4:ℕ)=24:=by decide
 have a:(X:L[X])^24*(X^29*resultant V W 4 5)=X^24*resultant h f 4 5:=by
  simpa only[l,e,pow_add,mul_assoc] using r
 exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) a
lemma mg4 (m:ℕ) (f h V W:BiPoly L) (P:L[X]) (x y:L)
  (a:P.eval x=y) (b:f.eval P=h.eval P*P.derivative)
  (l:afW (tU x y h)=C (X:L[X])^m*V)
  (n:afW (aim (tU x y f) (tU x y h))=C (X:L[X])^(m+2)*W):
  ∃ U:L[X],X*U=taylor x P-C y/\(X:L[X])^m*V.eval U=taylor x (h.eval P) /\
   V.eval U∣W.eval U:=by
 have first:(taylor x P-C y).eval 0=0:=by simp[taylor_eval,a]
 obtain⟨U,u⟩:=X_dvd_iff.mpr (by simpa only[coeff_zero_eq_eval_zero] using first)
 have j:=congrArg (fun p:BiPoly L=>p.eval U) l
 have k:=congrArg (fun p:BiPoly L=>p.eval U) n
 have e:(C (X:L[X])*X:BiPoly L).eval U=taylor x P-C y:=by
  rw[eval_mul,eval_C,eval_X]
  exact u.symm
 simp only[afW,coe_compRingHom,eval_comp,e,eval_mul,eval_pow,eval_C,unu] at j
 simp only[afW,coe_compRingHom,eval_comp,e,eval_mul,eval_pow,eval_C] at k
 have c:X*taylor x (f.eval P)+(taylor x P-C y)*taylor x (h.eval P)=X^(m+2)*W.eval U:=by
  unfold aim at k
  simpa only[eval_add,eval_mul,eval_C,eval_X,unu] using k
 rw[b,taylor_mul,taylor_derivative] at c
 have g:X^2∣taylor x P-C y+X*(taylor x P).derivative:=by
  rw[X_pow_dvd_iff]
  intro i o
  rcases(show i=0\/i=1 by omega) with rfl|rfl
  ·simp[coeff_add,coeff_sub,coeff_X_mul,taylor_coeff_zero,a]
  ·rw[coeff_add,coeff_sub]
   have e:(X*(taylor x P).derivative).coeff 1=(taylor x P).coeff 1:=by
    rw[mul_comm,show (1:ℕ)=0+1 by decide,coeff_mul_X,coeff_derivative]
    simp
   simp[e,CharTwo.add_self_eq_zero]
 obtain⟨D,d⟩:=g
 have w:X^(m+2)*W.eval U=X^(m+2)*(V.eval U*D):=by
  rw[<-c]
  calc
   _=taylor x (h.eval P)*(taylor x P-C y+X*(taylor x P).derivative):=by ring
   _=_:=by rw[j,d,pow_add];ring
 exact⟨U,u.symm,j.symm,⟨D,mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) w⟩⟩
lemma mg5 (m:ℕ) (f h V W:BiPoly L) (P:L[X]) (x y:L)
  (b:P.eval x=y) (a:f.eval P=h.eval P*P.derivative) (d:h.eval P≠0)
  (k:afW (tU x y h)=C (X:L[X])^m*V)
  (l:afW (aim (tU x y f) (tU x y h))=C (X:L[X])^(m+2)*W):
  ∃ U:L[X],X*U=taylor x P-C y/\V.eval U≠0 /\
   m+ulg V W U=rootMultiplicity x (h.eval P):=by
 obtain⟨U,sec,eq,dvd⟩:=mg4 m f h V W P x y b a k l
 have e:V.eval U≠0:=by
  intro n
  rw[n,mul_zero] at eq
  exact d ((taylorEquiv x).injective (by simpa using eq.symm))
 have c (j:ℕ):j<=ulg V W U↔j+m<=rootMultiplicity x (h.eval P):=by
  rw[eeo V W U e,show j+m=m+j by omega,le_rootMultiplicity_iff d,
   <-uqU,<-eq,pow_add]
  rw[mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)]
  exact⟨fun⟨h,_⟩ => h,fun h=>⟨h,h.trans dvd⟩⟩
 have p:=(c (ulg V W U)).mp le_rfl
 have o:rootMultiplicity x (h.eval P)<=m+ulg V W U:=by
  by_contra! g
  exact(Nat.not_succ_le_self _) ((c (ulg V W U+1)).mpr (by omega))
 exact⟨U,sec,e,by omega⟩
lemma lO8 [Infinite L] (B:ℕ) (f h:BiPoly L) (x y:L)
  (G:f.natDegree<=5) (H:h.natDegree=4)
  (i:resultant f h 5 4≠0)
  (J:Oi (tU x y h) 5)
  (l:¬Oi (tU x y h) 6)
  (S:Oi (aim (tU x y f) (tU x y h)) 7):
  ∃ E:bOe (taylor x (resultant f h 5 4)) 29,
   (∀ e∈E.entries,1< e.1.length)/\∀ P:L[X],
   P.eval x=y->h.eval P≠0->f.eval P=h.eval P*P.derivative ->
   rootMultiplicity x (h.eval P)<=B ->
   aAQ E.entries (taylor x P)+5=rootMultiplicity x (h.eval P):=by
 let A:=tU x y f
 let n:=tU x y h
 obtain⟨V,dv⟩:=upL n 5 J
 obtain⟨W,dw⟩:=upL (aim A n) 7 S
 have u:n.natDegree=4:=(uo8 h x y).trans H
 have d:(X:L[X])^29*resultant V W 4 5=taylor x (resultant f h 5 4):=by
  rw[mLN A n V W u.le dv dw]
  change resultant (tU x y h) (tU x y f) 4 5=_
  rw[djO h f x y 4 5 H G]
  have F:resultant h f 4 5=resultant f h 5 4:=by
   simpa only[show (-1:L[X])^(4*5:ℕ)=1 by norm_num,one_mul] using resultant_comm h f 4 5
  rw[F]
  simp[taylor_apply,add_comm]
 have g:resultant V W 4 5≠0:=by
  intro z
  rw[z,mul_zero] at d
  exact i ((taylorEquiv x).injective (by simpa using d.symm))
 have M:V≠0:=by
  intro v
  apply g
  rw[v,resultant_zero_left]
  simp
 have N:W≠0:=by
  intro v
  apply g
  rw[v,resultant_zero_right]
  simp
 have c (q:BiPoly L):(afW q).natDegree<=q.natDegree:=
  natDegree_le_iff_coeff_eq_zero.mpr fun j m=>by
   rw[aUF,coeff_eq_zero_of_natDegree_lt m,mul_zero]
 have vD:V.natDegree<=4:=by
  have e:=(c n).trans u.le
  rw[dv,natDegree_mul (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero)) M,natDegree_pow,natDegree_C,
   mul_zero,zero_add] at e
  exact e
 have wD:W.natDegree<=5:=by
  have O:(aim A n).natDegree<=5:=by
   unfold aim
   apply(natDegree_add_le _ _).trans
   apply max_le
   ·exact(natDegree_C_mul_le _ _).trans ((uo8 f x y).le.trans G)
   ·have t:=natDegree_mul_le (p:=(X:BiPoly L)) (q:=n)
    rw[natDegree_X,u] at t
    exact t
  have D:=(c _).trans O
  rw[dw,natDegree_mul (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero)) N,natDegree_pow,natDegree_C,
   mul_zero,zero_add] at D
  exact D
 have vr:residue V≠0:=uxE _ _ _ J l dv
 obtain⟨R⟩:=egp B V W 4 5 (by decide) (by decide) vD wD M N (Or.inl vr)
 let entries:=R.events.map (fun e=>(y::e.1,e.2))
 have o (e:Event L) (l:e∈entries):1< e.1.length:=by
  obtain⟨j,m,rfl⟩:=List.mem_map.mp l
  have w:=List.length_pos_iff.mpr (R.nonemptyKey _ m)
  simpa only[List.length_cons] using Nat.succ_lt_succ w
 refine⟨⟨entries,?_,?_,?_,?_,?_⟩,o,?_⟩
 ·apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun{a b} ne eq=>ne (List.cons.inj eq).2) R.distinct
 ·intro e l
  obtain⟨j,m,rfl⟩:=List.mem_map.mp l
  exact R.positive j m
 ·intro e l z
  have t:=o e l
  rw[z,List.length_nil] at t
  omega
 ·change X^(29+aOY entries)∣_
  have e:aOY entries=aOY R.events:=by simp[aOY,entries,List.map_map,Function.comp_def]
  rw[e,pow_add,<-d]
  exact mul_dvd_mul dvd_rfl R.spend
 ·intro j m
  obtain⟨e,hm,rfl⟩:=List.mem_map.mp m
  exact(R.weightUpper e hm).trans (by decide)
 ·intro P s Q k bd
  obtain⟨U,sec,un,ord⟩:=mg5 5 f h V W P x y s k Q dv dw
  have r:ulg V W U<=B:=by omega
  have T:taylor x P=C y+X*U:=by rw[sec];ring
  change aAQ entries (taylor x P)+_=_
  rw[hOK _ _ _ _ T,R.aQc _ un r]
  omega
end ProximityPrize.SubmissionBinaryLower.Ew
end
section
namespace ProximityPrize.SubmissionBinaryLower.Ew
open Polynomial ubi NQ
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2]
lemma mkw (p q:BiPoly L) (m j:ℕ) (g:j<=m)
  (f:afW p=C (X:L[X])^m*q):
  (residue q).coeff j=(p.coeff j).coeff (m-j):=by
 have a:=congrArg (fun p:BiPoly L=>p.coeff j) f
 simp only[aUF,<-C_pow,coeff_C_mul] at a
 have b:(X:L[X])^j*(p.coeff j)=(X:L[X])^j*(X^(m-j)*(q.coeff j)):=by
  rw[<-mul_assoc,<-pow_add,Nat.add_sub_of_le g]
  exact a
 have e:=mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) b
 have c:=congrArg (fun q:L[X]=>q.coeff (m-j)) e
 have d:((X:L[X])^(m-j)*q.coeff j).coeff (m-j)=(q.coeff j).coeff 0:=by
  simpa only[zero_add] using coeff_X_pow_mul (q.coeff j) (m-j) 0
 rw[d] at c
 rw[residue,coeff_map]
 exact(coeff_zero_eq_eval_zero _).symm.trans c.symm
lemma hRh (p q:BiPoly L) (m:ℕ)
  (zero:∀ j,j%2=1->j<=m->(p.coeff j).coeff (m-j)=0)
  (a:afW p=C (X:L[X])^m*q):
  ∀ j,j%2=1->(residue q).coeff j=0:=by
 intro j e
 by_cases h:j<=m
 ·rw[mkw p q m j h a,zero j e h]
 ·exact coeff_eq_zero_of_natDegree_lt ((uzK _ _ _ a).trans_lt (by omega))
end ProximityPrize.SubmissionBinaryLower.Ew
end
section
namespace ProximityPrize.SubmissionBinaryLower.Ew
open Polynomial lY ubi NQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
lemma l59 (D:kA) (i:I) (j:ℕ) (a:j%2=1):
  (tU (BinaryIRSProfile.domain i) (D.y i) D.f1).coeff j=0:=by
 rw[D.u22,finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro k _
 rw[coeff_C_mul_X_pow,if_neg (by omega)]
lemma l58 (D:kA) (i:I) (a b:ℕ)
  (f:a%2=1) (g:b%2=1):
  ((tU (BinaryIRSProfile.domain i) (D.y i) D.f0).coeff b).coeff a=0:=by
 rw[D.uwD,finsetSum_coeff,finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro j _
 rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg (by omega),zero_add]
 split_ifs
 ·rw[<-expand_eq_comp_X_pow,coeff_expand (by decide:0<2)]
  have c:¬2∣a:=by
   intro d
   have e:=Nat.mod_eq_zero_of_dvd d
   omega
  rw[if_neg c]
 ·simp
end ProximityPrize.SubmissionBinaryLower.Ew
end
section
namespace ProximityPrize.SubmissionBinaryLower.Ew
open Polynomial ubi ubw NQ lY
open scoped Classical BigOperators
set_option maxHeartbeats 3400000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
section Common
variable {L:Type*} [CommRing L] [CharP L 2]
private def aZD (Q:LocalPoly L) (m:ℕ):Prop:=
 ∀ i j,i+2*j< m->acO Q i j=0
private lemma ehL (Q:LocalPoly L):aZD Q 0:=
 fun _ _ h=>False.elim (by omega)
private lemma mfs {Q:LocalPoly L} {m n:ℕ} (a:m<=n) (h:aZD Q n):
 aZD Q m:=fun _ _ k=>h _ _ (k.trans_le a)
private lemma hUm {f g:LocalPoly L} {m:ℕ} (c:aZD f m) (d:aZD g m):
  aZD (f+g) m:=by
 intro i j q
 have a:=c i j q
 have b:=d i j q
 unfold acO at a b ⊢
 simp[a,b]
private lemma drH {f g:LocalPoly L} {m n:ℕ} (e:aZD f m) (k:aZD g n):
  aZD (f*g) (m+n):=by
 intro i j q
 unfold acO
 rw[coeff_mul,udi]
 apply Finset.sum_eq_zero
 intro a c
 rw[coeff_mul]
 apply Finset.sum_eq_zero
 intro b d
 have x:=Finset.mem_antidiagonal.mp c
 have y:=Finset.mem_antidiagonal.mp d
 by_cases h:a.1+2*b.1< m
 ·have z:=e a.1 b.1 h
  unfold acO at z
  rw[z,zero_mul]
 ·have z:=k a.2 b.2 (by omega)
  unfold acO at z
  rw[z,mul_zero]
private lemma hUn {f:LocalPoly L} {n:ℕ} (h:aZD f n) (m:ℕ):
  aZD (f^m) (n*m):=by
 induction m with
 | zero=>simpa using ehL (1:LocalPoly L)
 | succ m ih=>simpa only[pow_succ,Nat.mul_succ] using drH ih h
private lemma hUo {J:Type*} (s:Finset J) (m:ℕ) (f:J->LocalPoly L)
  (a:∀ j∈s,aZD (f j) m):aZD (∑ j∈s,f j) m:=by
 intro i j c
 unfold acO
 rw[finsetSum_coeff,finsetSum_coeff]
 exact Finset.sum_eq_zero fun r b=>a r b i j c
private noncomputable def cQJ:L→+*LocalPoly L:=
 Polynomial.C.comp (Polynomial.C.comp Polynomial.C)
private noncomputable def cdJ (x:L):L[X]→+*LocalPoly L:=
 eval₂RingHom cQJ (locC x+ags)
private noncomputable def bah (x y:L):BiPoly L→+*LocalPoly L:=
 eval₂RingHom (cdJ x) (locC y+(aee+ags*adW))
private noncomputable def ept (x y:L):ContactPoly L→+*LocalPoly L:=
 eval₂RingHom (bah x y) adW
private lemma l09 (x y:L) {w W:ℕ} (b:KerDIdx w W 1->L):
  expand _ 2 (∑ e,locC (b e)*udF x y e.val)=
   ept x y (∑ e,cC (b e)*ucS e.val):=by
 rw[map_sum,map_sum]
 apply Finset.sum_congr rfl
 intro e _
 have t:(expand (L[X][X]) 2 (ags:LocalPoly L))=ags^2:=by simp[ags]
 have u:
   (expand (L[X][X]) 2 (localU:LocalPoly L))=(aee+ags*adW)^2:=by
  unfold localU
  have z:(2:LocalPoly L)=0:=CharTwo.two_eq_zero
  simp only[map_add,map_mul,map_pow,aee,adW,ags,expand_C,expand_X]
  linear_combination -(C (Polynomial.X:L[X][X])*X*C (C Polynomial.X))*z
 unfold udF ucS
 simp only[map_mul,map_pow,map_add,u,t,ags,aee,adW,locC,expand_C,expand_X]
 simp[ept,bah,cdJ,cQJ,cC,cX,cY,cR,locC,adW,aee,ags,
  map_mul,map_pow,map_add,CharTwo.add_self_eq_zero]
 have a (r s z u v:LocalPoly L):
   u+(v+r*s)+(z+s)*r=u+z*r+v:=by
  have z:(2:LocalPoly L)=0:=CharTwo.two_eq_zero
  linear_combination r*s*z
 rw[a]
 try simp only[CharTwo.add_sq]
 ring_nf
 simp[CharTwo.two_eq_zero]
 ring
private lemma hz5 (x y:L) (p:BiPoly L):
  bah x y p=bah 0 0 (tU x y p):=by
 have a:cdJ x=(cdJ 0).comp (compRingHom (C x+X)):=by
  ext<;>simp[cdJ,cQJ,locC,ags]
 let m:BiPoly L→+*BiPoly L:=(compRingHom (C (C y)+X)).comp
  (mapRingHom (compRingHom (C x+X)))
 have e:bah x y=(bah 0 0).comp m:=by
  ext<;>simp[bah,cdJ,cQJ,locC,aee,ags,adW,m,Dvd.dvd]
 change bah x y p=(bah 0 0).comp m p
 rw[e]
end Common
section Field
variable {L:Type*} [Field L] [CharP L 2]
private lemma hzZ (p:BiPoly L) (m:ℕ)
  (d:Oi p m):aZD (bah 0 0 p) m:=by
 have c:aZD (ags:LocalPoly L) 1:=by
  intro i j a
  have k:i=0:=by omega
  have l:j=0:=by omega
  subst i
  subst j
  simp[acO,ags]
 have g:aZD (aee:LocalPoly L) 1:=by
  intro i j a
  have k:i=0:=by omega
  have l:j=0:=by omega
  subst i
  subst j
  simp[acO,aee]
 have f:aZD (aee+ags*adW:LocalPoly L) 1:=
  hUm g (by simpa using drH c (ehL (adW:LocalPoly L)))
 rw[p.as_sum_range_C_mul_X_pow,map_sum]
 refine hUo _ _ _ (fun j _=> ?_)
 rw[(p.coeff j).as_sum_range_C_mul_X_pow,map_mul]
 have e:bah 0 0 (C (∑ i∈Finset.range ((p.coeff j).natDegree+1),
   C ((p.coeff j).coeff i)*X^i))=
   ∑ i∈Finset.range ((p.coeff j).natDegree+1),
    locC ((p.coeff j).coeff i)*ags^i:=by
  simp[bah,cdJ,cQJ,locC,map_sum,map_mul,map_pow]
 rw[e,Finset.sum_mul]
 refine hUo _ _ _ (fun i _=> ?_)
 by_cases b:m<=i+j
 ·have z:=drH (ehL (locC ((p.coeff j).coeff i)))
   (hUn c i)
  have n:=drH z (hUn f j)
  have h:bah 0 0 (X^j:BiPoly L)=(aee+ags*adW)^j:=
   by simp[bah,locC]
  rw[h]
  apply mfs b
  simpa only[one_mul,zero_add] using n
 ·have zero:(p.coeff j).coeff i=0:=d i j (by omega)
  rw[zero]
  simp[locC,zero_mul,aZD,acO]
lemma fud (x y:L) {w W k:ℕ} (c:KerDIdx w W 1->L)
  (f h:BiPoly L)
  (b:(∑ e,cC (c e)*ucS e.val)=(C f+C h*X:ContactPoly L))
  (g:Oi (tU x y f) (2*k+1))
  (l:Oi (tU x y h) (2*k+1)):
  twOrdGE (∑ e,locC (c e)*udF x y e.val) (k+1):=by
 let A:= ∑ e,locC (c e)*udF x y e.val
 have a:expand (L[X][X]) 2 A=bah x y f+bah x y h*adW:=by
  have e:=l09 x y c
  rw[b,map_add,map_mul] at e
  simpa [A,ept] using e
 have e:aZD (expand (L[X][X]) 2 A) (2*k+1):=by
  rw[a,hz5 x y f,hz5 x y h]
  apply hUm (hzZ _ _ g)
  simpa using drH (hzZ _ _ l) (ehL (adW:LocalPoly L))
 intro i j d
 have z:=e (2*i) j (by omega)
 unfold acO at z ⊢
 change ((expand (L[X][X]) 2 A).coeff (2*i)).coeff j=0 at z
 rw[coeff_expand_mul' (by decide:0<2)] at z
 exact z
end Field
end ProximityPrize.SubmissionBinaryLower.Ew
end
namespace ProximityPrize.SubmissionBinaryLower.Ew
section
open Polynomial lY ubi NQ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2800000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
lemma l52 (D:kA) (i:I):
  ((tU (BinaryIRSProfile.domain i) (D.y i) D.f1).coeff 4).coeff 1=
   ((tU (BinaryIRSProfile.domain i) (D.y i) D.f0).coeff 5).coeff 0:=by
 rw[D.u22,D.uwD,Fin.sum_univ_three,Fin.sum_univ_three]
 simp only[Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow]
 norm_num
 have b (p:K[X]):(X*p).coeff 1=p.coeff 0:=by
  simpa only[Nat.zero_add] using (coeff_X_mul p 0)
 have a (p:K[X]):(p.comp (X^2)).coeff 1=0:=by
  rw[<-expand_eq_comp_X_pow,coeff_expand (by decide:0<2)]
  simp
 exact a _
lemma l6n (D:kA) (i:I) (a:D.k i=3)
  (d:((tU (BinaryIRSProfile.domain i) (D.y i) D.f0).coeff 5).coeff 0≠0):
  let f:=tU (BinaryIRSProfile.domain i) (D.y i) D.f0
  let h:=tU (BinaryIRSProfile.domain i) (D.y i) D.f1
  Oi h 5/\¬Oi h 6/\Oi (aim f h) 7:=by
 refine⟨?_,?_,?_⟩
 ·intro u v b
  exact(D.unm i).2 u v (by rw[a];exact b)
 ·intro c
  exact d ((l52 D i).symm.trans (c 1 4 (by decide)))
 ·simpa only[a,show (2*3+1:ℕ)=7 by decide] using hHO D i
end
section
open Polynomial ubi ubw NQ lY
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucZ ucz ueP udD
open ubx (linePow)
open scoped Classical BigOperators
set_option maxHeartbeats 2600000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
lemma urd {M:Type*} [Field M] [CharP M 2] (p:BiPoly M) (x y:M):
  residue (tU x y p)=taylor y (p.map (evalRingHom x)):=by
 unfold residue tU
 rw[Polynomial.map_comp,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,Polynomial.map_map]
 have a:(evalRingHom (0:M)).comp (compRingHom (C x+X))=evalRingHom x:=by
  apply RingHom.ext
  intro q
  change (q.comp (C x+X)).eval 0=q.eval x
  simp[eval_comp]
 rw[a]
 simp[taylor_apply,add_comm]
lemma mjx (D:kA) (i:I)
  (d:D.F=(C D.f0+C D.f1*X:ContactPoly K))
  (a:¬twOrdGE
   (∑ e,locC (D.f_coord e)*udF (BinaryIRSProfile.domain i) (D.y i) e.val) (D.k i+1))
  (n:0< D.k i):
  let f:=tU (BinaryIRSProfile.domain i) (D.y i) D.f0
  let h:=tU (BinaryIRSProfile.domain i) (D.y i) D.f1
  ∃ m,(m=2*D.k i-1\/m=2*D.k i)/\Oi f m/\Oi h m /\
   (¬Oi f (m+1)\/¬Oi h (m+1)):=by
 intro f h
 have g:=D.unm i
 have j:Oi f (2*D.k i-1):=g.1
 have l:Oi h (2*D.k i-1):=g.2
 have b:(∑ e,cC (D.f_coord e)*ucS e.val)=
   (C D.f0+C D.f1*X:ContactPoly K):=by
  rw[<-d,kA.F]
 by_cases v:Oi f (2*D.k i)/\Oi h (2*D.k i)
 ·refine⟨2*D.k i,Or.inr rfl,v.1,v.2,?_⟩
  by_contra! c
  exact a (fud (BinaryIRSProfile.domain i) (D.y i)
   D.f_coord D.f0 D.f1 b c.1 c.2)
 ·refine⟨2*D.k i-1,Or.inl rfl,j,l,?_⟩
  have e:2*D.k i-1+1=2*D.k i:=by omega
  rwa [e,<-not_and_or]
