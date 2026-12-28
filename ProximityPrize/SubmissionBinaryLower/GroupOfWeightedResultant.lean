import ProximityPrize.SubmissionBinaryLower.Hybrid68Main
import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
import ProximityPrize.SubmissionBinaryLower.ExteriorLocator6407
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxReflectBox51
import Mathlib.Algebra.BigOperators.Option
set_option Elab.async false
set_option linter.all false
section
namespace ProximityPrize.SubmissionBinaryLower.uAYK
open Polynomial ubi ubw ucq
open uck uf8 ucz ucK ubo
open udC uAYJ uf4 ubt
open und ujb ut1 ucV
open scoped BigOperators Classical
set_option maxHeartbeats 3000000
variable {K:Type} [Field K] [CharP K 2] {I:Type*} [Fintype I] [DecidableEq I]
end ProximityPrize.SubmissionBinaryLower.uAYK
section
namespace ProximityPrize.SubmissionBinaryLower.umc
open Polynomial ubi ubw ucq ucK
open ucT.Weighted ucV BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 2000000
variable {K I:Type*} [Field K] [CharP K 2] [DecidableEq I]
local notation "Tri" => Jas (Polynomial K)
noncomputable def fibre (x:K):Tri:=C (Polynomial.X-C (C x))
noncomputable def locator (x:I ↪ K) (S:Finset I) (b:ℕ):Tri:= ∏ i∈S,(fibre (x i))^(2*b)
theorem fibre_ne (x:K):fibre x≠0:=C_ne_zero.mpr (X_sub_C_ne_zero _)
theorem loc_ne (x:I ↪ K) (S:Finset I) (b:ℕ):locator x S b≠0:=
 Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (fibre_ne (x i))
theorem factored (x:I ↪ K) (S:Finset I) (b:ℕ) (p:Tri) (hp:p≠0)
  (hd:∀ i∈S,fibre (x i)^(2*b)∣p) :
  ∃ q:Tri,q≠0/\p=locator x S b*q:=by
 have h:locator x S b∣p:=by
  apply Finset.prod_dvd_of_coprime
  ·intro i _ j _ hne
   have hu:IsUnit (x i-x j):=(sub_ne_zero.mpr (x.injective.ne hne)).isUnit
   have hu':IsUnit (C (x i)-C (x j)):=by rw[←map_sub];exact hu.map C
   exact ((isCoprime_X_sub_C_of_isUnit_sub hu').map C).pow
  ·exact hd
 obtain ⟨q,eq⟩:=h
 exact ⟨q,fun hz => hp (by rw[eq,hz,mul_zero]),eq⟩
theorem kEz (w:ℕ) (p:(Polynomial K)[X]) (hn:p≠0) :
  ubm (C p) w=p.natDegree:=by
 unfold ubm
 rw[support_C hn]
 simp
private theorem weight_one (w:ℕ):ubm (1:Tri) w=0:=by
 rw[show (1:Tri)=C (1:(Polynomial K)[X]) by simp,kEz _ _ one_ne_zero,natDegree_one]
theorem zzk (x:K) (w:ℕ):ubm (fibre x) w=1:=by
 unfold fibre;rw[kEz _ _ (X_sub_C_ne_zero _),natDegree_X_sub_C]
theorem kEB (x:I ↪ K) (S:Finset I) (b w:ℕ) :
  ubm (locator x S b) w=2*b*S.card:=by
 classical
 induction S using Finset.induction_on with
 | empty => simp[locator,weight_one]
 | insert i S hi ih =>
  rw[Finset.card_insert_of_notMem hi,Nat.mul_add,Nat.mul_one]
  change ubm (∏ j∈insert i S,fibre (x j)^(2*b)) w=_
  rw[Finset.prod_insert hi]
  change ubm (fibre (x i)^(2*b)*locator x S b) w=_
  rw[uwM _ _ _ (pow_ne_zero _ (fibre_ne _)) (loc_ne x S b)]
  have hpow (n:ℕ):ubm (fibre (x i)^n) w=n:=by
   induction n with
   | zero => simp[weight_one]
   | succ n h => rw[pow_succ,uwM _ _ _ (pow_ne_zero _ (fibre_ne _)) (fibre_ne _),h,zzk]
  rw[hpow];change 2*b+ubm (locator x S b) w=_
  rw[ih,add_comm]
theorem zzl (x z:K) (P:K[X]):BCHKSSubstitutionVanish.triEval (fibre x) z P=Polynomial.X-C x:=by
 rw[←uiw.YQO]
 simp[fibre,uiw.YQF]
theorem curve_ne (x:I ↪ K) (S:Finset I) (b:ℕ) (z:K) (P:K[X]) :
  BCHKSSubstitutionVanish.triEval (locator x S b) z P≠0:=by
 rw[←uiw.YQO]
 simp only[locator,map_prod,map_pow]
 exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (by
  rw[uiw.YQO,zzl];exact X_sub_C_ne_zero _))
theorem u8K (p l r:Tri) (hp:p≠0) (eq:p=l*r) (H:ℕ)
  (hcap:∀ j a,((p.coeff j).coeff a).natDegree<=H) :
  ∀ j a,((r.coeff j).coeff a).natDegree<=H:=by
 have hl:l≠0:=fun hz => hp (by rw[eq,hz,zero_mul])
 have hr:r≠0:=fun hz => hp (by rw[eq,hz,mul_zero])
 have hCp:mixed 0 (C p)<=H:=by
  rw[ujW];intro k j a hn
  by_cases hz:k=0
  ·subst k;simpa using hcap j a
  ·simp[coeff_C,hz] at hn
 have hmul:mixed 0 (C p)=mixed 0 (C l:Jf9 (Polynomial K))+mixed 0 (C r):=by
  rw[eq,map_mul,mixed_mul 0 (C_ne_zero.mpr hl) (C_ne_zero.mpr hr)]
 have aJ:mixed 0 (C r)<=H:=by omega
 intro j a;by_cases hz:(r.coeff j).coeff a=0
 ·simp[hz]
 ·have hn:(((C r:Jf9 (Polynomial K)).coeff 0).coeff j).coeff a≠0:=by simpa using hz
  simpa using (ujW 0 H (C r)).mp aJ 0 j a hn
end ProximityPrize.SubmissionBinaryLower.umc
end
section
namespace ProximityPrize.SubmissionBinaryLower.up3
open Polynomial ubi ucq umc ucV
open scoped Classical
set_option maxHeartbeats 1500000
variable {K I:Type*} [Field K] [CharP K 2] [DecidableEq I]
theorem fibre_ord (a x:K) (y:K[X]):lineOrd (fibre a) x y<=(if a=x then 1 else 0):=by
 by_cases h:a=x
 ·subst a;rw[if_pos rfl]
  by_contra bad
  have hz:=(YQC (fibre_ne x) x y 2).mpr (by omega) 1 0 (by decide)
  change (((uiq x y (fibre x)).coeff 0).coeff 1)=0 at hz
  have he:uiq x y (fibre x)=C (Polynomial.X:Polynomial (Polynomial K)):=by
   unfold fibre
   rw[map_sub,map_sub,kdc,u7h,←map_sub,add_sub_cancel_right]
  simp[he] at hz
 ·rw[if_neg h]
  have ne:evalXAt (fibre a) x≠0:=by
   have hx:x-a≠0:=sub_ne_zero.mpr (Ne.symm h)
   simpa [fibre,evalXAt,←map_sub] using hx
  exact (YQV x y ne).trans_eq (natDegree_C _)
theorem ord_le (x:I ↪ K) (S:Finset I) (b:ℕ) (i:I) (y:K[X]) :
  lineOrd (locator x S b) (x i) y<=if i∈S then 2*b else 0:=by
 classical
 induction S using Finset.induction_on with
 | empty =>
  have h:=YQK (fibre_ne (x i)) (x i) y 0
  simpa [locator,h] using le_of_eq h
 | insert j S hj ih =>
  have hp:locator x (insert j S) b=fibre (x j)^(2*b)*locator x S b:=by simp[locator,hj]
  rw[hp,u7g (pow_ne_zero _ (fibre_ne _)) (loc_ne x S b),YQK (fibre_ne _)]
  have h:=fibre_ord (x j) (x i) y
  by_cases hji:j=i
  ·subst j
   simp only[ite_true] at h
   simp only[hj,ite_false] at ih
   rw[if_pos (Finset.mem_insert_self _ _)]
   have hh:=Nat.mul_le_mul_left (2*b) h
   omega
  ·have aJ:=x.injective.ne hji
   rw[if_neg aJ] at h
   rw[show lineOrd (fibre (x j)) (x i) y=0 by omega,Nat.mul_zero,Nat.zero_add]
   simpa [Finset.mem_insert,Ne.symm hji] using ih
theorem kED (x:I ↪ K) (S:Finset I) (b:ℕ) (i:I) (y:K[X])
  (p r:Jas (Polynomial K)) (hr:r≠0) (eq:p=locator x S b*r) :
  lineOrd p (x i) y<=(if i∈S then 2*b else 0)+lineOrd r (x i) y:=by
 rw[eq,u7g (loc_ne x S b) hr]
 exact Nat.add_le_add_right (ord_le x S b i y) _
end ProximityPrize.SubmissionBinaryLower.up3
end
namespace ProximityPrize.SubmissionBinaryLower.ucU
open Polynomial ubi ucV ucT.Weighted
open uAYK umc up3
open scoped BigOperators Classical
set_option maxHeartbeats 1600000
variable {K:Type} [Field K] [CharP K 2] {I:Type*} [DecidableEq I] [Fintype I]
def charge (k:ℕ):ℤ:=2*(min k 3:ℕ)-1
end ProximityPrize.SubmissionBinaryLower.ucU
section
namespace ProximityPrize.SubmissionBinaryLower.BinaryWeightedMultiplicity
open Polynomial ubi ubw ucq ucU
open ucz uck ucK uf8
open ubt urK BCHKSSubstitutionVanish ucV ucT.Weighted
open scoped BigOperators
set_option maxHeartbeats 2000000
def mult (m d k:ℕ):=(m-d)+(3-min k 3)*d
theorem point (m d k:ℕ) (hd:d<=m) :
  2*(mult m d k:ℤ)+(d:ℤ)*charge k=2*(m:ℤ)+3*d:=by
 have h:min k 3<=3:=Nat.min_le_right _ _
 unfold mult charge
 push_cast [Nat.cast_sub hd,Nat.cast_sub h]
 ring
theorem root_load {I:Type*} (S:Finset I) (k:I-> ℕ) (m d A W:ℕ) (a lo:ℤ)
  (hd:d<=m) (fits:A<=S.card) (gap:lo<=a-∑ i∈S,charge (k i))
  (budget:(W:ℤ)<(2*(m:ℤ)+3*d)*A-d*(a-lo)) :
  (W:ℤ)+2*(m-d:ℕ)*((S.card:ℤ)-A)<∑ i∈S,(2*(mult m d (k i):ℤ)):=by
 have all:=Finset.sum_congr (s₁:=S) rfl (fun i _ => point m d (k i) hd)
 simp only[Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at all
 have aJ:(0:ℤ)<=d:=by positivity
 have extra:(0:ℤ)<=(S.card:ℤ)-A:=sub_nonneg.mpr (by exact_mod_cast fits)
 rw[Nat.cast_sub hd]
 rw[←Finset.mul_sum]
 nlinarith only[all,budget,mul_le_mul_of_nonneg_left gap aJ,mul_nonneg aJ extra]
theorem residual {I:Type*} (S:Finset I) (k:I-> ℕ) (m d s A W:ℕ) (a lo hi:ℤ)
  (hd:d<=m) (fits:A<=S.card) (lg:lo<=a-∑ i∈S,charge (k i))
  (ug:a-∑ i∈S,charge (k i)<=hi)
  (budget:(W:ℤ)<(2*(m:ℤ)+3*d)*A-d*(a-lo)) (L:I-> ℤ)
  (ord:∀ i∈S,2*(mult m d (k i):ℤ)+(s:ℤ)*charge (k i)<=L i) :
  (W:ℤ)+s*a-(∑ i∈S,L i)+2*(m-d:ℕ)*((S.card:ℤ)-A)<=s*hi:=by
 have paid:=root_load S k m d A W a lo hd fits lg budget
 have total:=Finset.sum_le_sum ord
 simp only[Finset.sum_add_distrib,←Finset.mul_sum] at total paid
 nlinarith only[total,paid,mul_le_mul_of_nonneg_left ug (Int.natCast_nonneg s)]
theorem zzo {K I:Type*} [Field K] (x:I ↪ K)
  (S:Finset I) (k:I-> ℕ) (m d A W:ℕ) (a lo:ℤ)
  (hd:d<=m) (fits:A<=S.card) (lg:lo<=a-∑ i∈S,charge (k i))
  (budget:(W:ℤ)<(2*(m:ℤ)+3*d)*A-d*(a-lo)) (p:K[X])
  (deg:p.natDegree<=W) (fit:∀ i∈S,((Polynomial.X:K[X])-C (x i))^(2*mult m d (k i))∣p):p=0:=by
 classical
 have div:(∏ i∈S,((Polynomial.X:K[X])-C (x i))^(2*mult m d (k i)))∣p:=by
  apply Finset.prod_dvd_of_coprime
  ·intro i _ j _ hij
   apply IsCoprime.pow
   exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
    (sub_ne_zero.mpr (fun he => hij (x.injective he))))
  ·exact fit
 by_contra ne
 have h:=(natDegree_le_of_dvd div ne).trans deg
 rw[natDegree_prod _ _ (fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _))] at h
 simp only[natDegree_pow,natDegree_X_sub_C,mul_one] at h
 have paid:=root_load S k m d A W a lo hd fits lg budget
 have e:(0:ℤ)<=(S.card:ℤ)-A:=sub_nonneg.mpr (by exact_mod_cast fits)
 have hn:(∑ i∈S,2*(mult m d (k i):ℤ))<=W:=by exact_mod_cast h
 nlinarith only[hn,paid,mul_nonneg (Int.natCast_nonneg (m-d)) e]
end ProximityPrize.SubmissionBinaryLower.BinaryWeightedMultiplicity
end
section
namespace ProximityPrize.SubmissionBinaryLower.BinaryWeightedMultiplicity
open Polynomial ubi ubw ucq ucU
open ucz uck ucK uf8
open ubt urK BCHKSSubstitutionVanish ucV ucT.Weighted
open scoped BigOperators
set_option maxHeartbeats 2200000
theorem kEL {K:Type} [Field K] [CharP K 2] {I:Type*} [Fintype I]
  {w W WF s q H T m d A:ℕ} (hw:1< w) (hs:1<=s) (height:H<=T) (hd:d<=m)
  (x:I ↪ K) (y:I->K[X]) (hy:∀ i,(y i).natDegree<=q) (k:I-> ℕ)
  (fc:Jsx w WF 1->K[X]) (F:Jf9 (Polynomial K))
  (repr:F=∑ e,cC (fc e)*ucS e.1) (weight:wdeg w F=WF)
  (hF:mixed q F=H) (sl:F.natDegree=1) (inv:JfU F=0)
  (irr:Irreducible F) (lift:Irreducible (kd2 F))
  (ord:∀ i,JsG (localized (x i) (y i) fc) (k i))
  (exactOrd:∀ i,∃ a b,a+b=k i/\JQK (localized (x i) (y i) fc) a b≠0)
  (gcap:q*(W/(w-1))<=T-H+1)
  (lcap:∀ i,q*(s+2*mult m d (k i))<=T-H+1)
  (budget:(∑ i,(JXx (mult m d (k i)) s q T-JXx (mult m d (k i)-k i) (s-1) q (T-H))) <
   JXB w W s q T-JXB w (W-WF) (s-1) q (T-H))
  (a lo hi:ℤ) (load:(W:ℤ)<(2*(m:ℤ)+3*d)*A-d*(a-lo)) :
  ∃ G:Jf9 (Polynomial K),let R:=resultant F G 1 s
   R≠0/\wdeg w G<=W/\mixed q G<=T/\
   (∀ i,2*(mult m d (k i):ℤ)+(s:ℤ)*charge (k i)<=lineOrd R (x i) (y i))/\
   ∀ (z:K) (P:K[X]) (S:Finset I),P.natDegree<=w->A<=S.card →
    (∀ i∈S,P.eval (x i)=(y i).eval z)->Jsy (ubu F z) P=0 →
    lo<=a-∑ i∈S,charge (k i)->a-∑ i∈S,charge (k i)<=hi →
    triEval R z P=0/\
    (W:ℤ)+s*a-(∑ i∈S,(lineOrd R (x i) (y i):ℤ))+2*(m-d:ℕ)*((S.card:ℤ)-A)<=s*hi:=by
 classical
 let mi i:=mult m d (k i)
 have loc i:=u7k (mi i) s q T ((lcap i).trans (by omega:T-H+1<=T+1))
 have loc' i:=u7k (mi i-k i) (s-1) q (T-H)
  ((Nat.mul_le_mul_left q (by dsimp[mi];omega:s-1+2*(mi i-k i)<=s+2*mult m d (k i))).trans (lcap i))
 have glob:=u25 w W s q T hw (by omega)
 have glob':=u25 w (W-WF) (s-1) q (T-H) hw
  ((Nat.mul_le_mul_left q (Nat.div_le_div_right (Nat.sub_le W WF))).trans gcap)
 have dim:(∑ i,Fintype.card (YMB (mi i) s q T))+
   Fintype.card (YMX w (W-WF) (s-1) q (T-H)) <
   Fintype.card (YMX w W s q T)+(∑ i,Fintype.card (YMB (mi i-k i) (s-1) q (T-H))):=by
  change (∑ i,(JXx (mi i) s q T-JXx (mi i-k i) (s-1) q (T-H)))<_ at budget
  simp_rw[←loc,←loc'] at budget
  rw[←glob,←glob',Finset.sum_sub_distrib] at budget
  apply Int.ofNat_lt.mp
  push_cast
  omega
 obtain ⟨u,v,_,_,proper,primary,_,gS,gW,gT⟩:=uACr.interpolate
  (β:=Fin 0) (ε:=Fin 0) (by omega:0< w) hs height mi k x y hy fc F repr hF.le irr
  (by omega:0< F.natDegree) inv lift ord exactOrd 0 (fun z _ => funext fun j => Fin.elim0 j)
  (by simpa only [weight,hF,sl,Fintype.card_fin,add_zero] using dim)
 rw[sl] at proper
 let G:=source q T u
 let R:=resultant F G 1 s
 have aJ:F.coeff 1≠0:=by rw[←sl,coeff_natDegree];exact leadingCoeff_ne_zero.mpr irr.ne_zero
 have hline i:2*(mi i:ℤ)+(s:ℤ)*charge (k i)<=(lineOrd R (x i) (y i):ℤ):=by
  have h:=kdi (by omega:0< w) hs (x i) (y i) fc (decode (width q T) u)
   (decode (YML q (T-H)) (v i)) (repr ▸ aJ) (ord i) (primary i) (repr ▸ proper)
  have hc:charge (k i)<=2*(k i:ℤ)-1:=by unfold charge;omega
  change _<=(lineOrd (resultant F G 1 s) (x i) (y i):ℤ)
  rw[repr]
  dsimp only at h
  change _<=(lineOrd (resultant (∑ e,cC (fc e)*ucS e.1) (source q T u) 1 s) (x i) (y i):ℤ) at h ⊢
  linarith only[h,mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg s)]
 refine ⟨G,proper,gW,gT,hline,?_⟩
 intro z P S deg count agree onF lower upper
 have bound:=uy6 w W (by omega) (ubu G z) P deg (uzR w W G gW z)
 have zero:=zzo x S k m d A W a lo hd count lower load _ bound (fun i mem =>
  fitted (x i) (y i) z P fc (decode (width q T) u) _ _ (primary i) (repr ▸ onF) (agree i mem))
 exact ⟨uxP F G 1 s sl.le gS (by omega) z P onF zero,
  residual S k m d s A W a lo hi hd count lower upper load _ (fun i _ => hline i)⟩
end ProximityPrize.SubmissionBinaryLower.BinaryWeightedMultiplicity
end
namespace ProximityPrize.SubmissionBinaryLower.ucP
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl ucn ubY ubY.ubN
open udk
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
noncomputable def kEy {D:ubN} (S:ubh D):Finset I:=
 Finset.univ.filter S.isU0
theorem kEJ {D:ubN} (S:ubh D) :
  S.R.natDegree+S.Q2.natDegree<=2*D.W_F-5*wY+1:=by
 have lo:=D.hWF_lo
 by_cases hz:S.R=0
 ·have e:=S.uAnA
  rw[hz,natDegree_zero]
  omega
 have h20:=S.uCZC
 have h21:=S.uCZD
 have h10:=S.uCZB
 have eq:S.R^2*S.Q2.comp (X^2)=(S.R*S.M20.comp (X^2))^2+
   (S.R*S.M21.comp (X^2))*(S.R*S.M10.comp (X^2)):=by
  simp only[ubh.Q2,add_comp,mul_comp,pow_comp]
  ring
 have b1:=natDegree_pow_le_of_le 2 h20
 have b2:((S.R*S.M21.comp (X^2))*(S.R*S.M10.comp (X^2))).natDegree<=2*(2*D.W_F-5*wY+1):=
  natDegree_mul_le.trans (by omega)
 have deg:(S.R^2*S.Q2.comp (X^2)).natDegree<=2*(2*D.W_F-5*wY+1):=by
  rw[eq]
  exact (natDegree_add_le _ _).trans (max_le b1 b2)
 have qn:S.Q2.comp (X^2)≠0:=fun z => S.ut9 ((uhb _).mp z)
 rw[natDegree_mul (pow_ne_zero _ hz) qn,natDegree_pow,ujX] at deg
 omega
theorem uvu {D:ubN} (S:ubh D) {i:I}
  (hi:i∈kEy S) :
  S.R.eval (BinaryIRSProfile.domain i)=
   (S.p.comp (X^2)).eval (BinaryIRSProfile.domain i)*D.y i:=by
 have h:S.isU0 i:=(Finset.mem_filter.mp hi).2
 unfold ubh.isU0 ubh.U_eval at h
 rw[eval_comp,eval_pow,eval_X]
 have e:=CharTwo.add_self_eq_zero (S.p.eval (BinaryIRSProfile.domain i^2)*D.y i)
 linear_combination h-e
end ProximityPrize.SubmissionBinaryLower.ucP
namespace ProximityPrize.SubmissionBinaryLower.ucD
section
open Polynomial ubi ubw ucn ucq ucV
open ueP (mapCPoly)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl ubY
open udD (cLiftZ uz7)
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
private theorem aD {w W s:ℕ} (x y:K) (fc:Jsx w W s->K) :
  mapCPoly Polynomial.C (∑ e,JQF (fc e)*udF x y e.val)=
   ∑ e,JQF (C (fc e))*udF (C x) (C y) e.val:=by
 rw[map_sum]
 apply Finset.sum_congr rfl
 intro e _
 simp[mapCPoly,udF,JQF,JQZ,JQY,JQX,JQT,
  Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X]
private theorem aF {w W s m:ℕ} (x y:K) (fc:Jsx w W s->K)
  (h:JsG (∑ e,JQF (fc e)*udF x y e.val) m) :
  JsG (∑ e,JQF (C (fc e))*udF (C x) (C y) e.val) m:=by
 rw[←aD]
 intro i j ij
 unfold JQK at *
 simp only[mapCPoly,coe_mapRingHom,coeff_map]
 have e:=h i j ij
 unfold JQK at e
 rw[e,Polynomial.map_zero]
theorem kEH {R S:Type*} [CommRing R] [CommRing S]
  (ι:R→+*S) (x y:R) (p:Jas R) :
  (YKV x y p).map (mapRingHom ι)=YKV (ι x) (ι y) (p.map (mapRingHom ι)):=by
 unfold YKV
 rw[Polynomial.map_comp,Polynomial.map_map,Polynomial.map_map,Polynomial.map_add,
  Polynomial.map_C,Polynomial.map_X,coe_mapRingHom,Polynomial.map_C]
 have coh:(mapRingHom ι).comp (compRingHom (C x+X))=
   (compRingHom (C (ι x)+X)).comp (mapRingHom ι):=by
  apply RingHom.ext
  intro q
  change (q.comp (C x+X)).map ι=(q.map ι).comp (C (ι x)+X)
  rw[Polynomial.map_comp,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X]
 rw[coh]
private theorem am (p:Jas K) (x y:K) :
  YQz (p.map (mapRingHom Polynomial.C)) x (C y)=
   (YKV x y p).map (mapRingHom Polynomial.C):=by
 rw[kEH,←u0S]
 unfold uiq YKV
 simp only[RingHom.comp_apply,coe_mapRingHom,coe_compRingHom]
 rw[Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
 simp only[coe_compRingHom,C_comp,add_comm]
theorem zzj (D:ubN) (i:I) :
  JQU (corrected (YKV (BinaryIRSProfile.domain i) (D.y i) D.f0)
   (YKV (BinaryIRSProfile.domain i) (D.y i) D.f1)) (2*D.k i+1):=by
 let x:=BinaryIRSProfile.domain i
 let y:=D.y i
 let fc (e:Jsx wY D.W_F 1):=C (D.f_coord e)
 have seeded:=aF x y D.f_coord (D.hvan i)
 have q:=kdg (k:=D.k i) D.hwY_pos x (C y) fc seeded
 have factor:(∑ e,cC (fc e)*ucS e.val)=cLiftZ D.F:=by
  unfold ubN.F
  exact (uz7 D.f_coord).symm
 rw[factor] at q
 dsimp only at q
 have f0:((cLiftZ D.F).coeff 0)=D.f0.map (mapRingHom Polynomial.C):=by
  unfold cLiftZ ubN.f0
  simp only[coeff_map,coe_mapRingHom]
 have f1:((cLiftZ D.F).coeff 1)=D.f1.map (mapRingHom Polynomial.C):=by
  unfold cLiftZ ubN.f1
  simp only[coeff_map,coe_mapRingHom]
 rw[f0,f1,am,am] at q
 let p:=corrected (YKV x y D.f0) (YKV x y D.f1)
 have e:p.map (mapRingHom (Polynomial.C:K→+*K[X])) =
   X*((YKV x y D.f1).map (mapRingHom Polynomial.C))+
    C (X:(Polynomial K)[X])*((YKV x y D.f0).map (mapRingHom Polynomial.C)):=by
  simp[p,corrected,Polynomial.map_add,Polynomial.map_C,Polynomial.map_mul,Polynomial.map_X,add_comm]
 intro a b ab
 have h:=q a b (by simpa using ab)
 rw[←e,coeff_map,Polynomial.coe_mapRingHom,coeff_map] at h
 exact C_injective (h.trans C_0.symm)
theorem kEM (D:ubN) (i:I) (two:D.k i=2) :
  JQU (corrected (YKV (BinaryIRSProfile.domain i) (D.y i) D.f0)
   (YKV (BinaryIRSProfile.domain i) (D.y i) D.f1)) 5:=by
 simpa only [two,show (2*2+1:ℕ)=5 by decide] using zzj D i
theorem uo8 {R:Type*} [CommRing R] (p:Jas R) (x y:R) :
  (YKV x y p).natDegree=p.natDegree:=by
 let f:R[X]→+*R[X]:=compRingHom (C x+X)
 have injective:Function.Injective f:=by
  have e:(⇑f:R[X]->R[X])=taylor x:=by
   funext p
   simp[f,taylor_apply,add_comm]
  rw[e]
  exact (taylorEquiv x).injective
 change ((p.map f).comp (C (C y)+X)).natDegree=p.natDegree
 rw[add_comm]
 exact (natDegree_taylor (p.map f) (C y)).trans (natDegree_map_eq_of_injective injective _)
theorem kEC {R:Type*} [CommRing R] (f g:Jas R)
  (x y:R) (m n:ℕ) (fd:f.natDegree=m) (gd:g.natDegree<=n) :
  resultant (YKV x y f) (YKV x y g) m n=(resultant f g m n).comp (C x+X):=by
 let mapX:R[X]→+*R[X]:=compRingHom (C x+X)
 have inj:Function.Injective mapX:=by
  have e:(⇑mapX:R[X]->R[X])=taylor x:=by
   funext p
   simp[mapX,taylor_apply,add_comm]
  rw[e]
  exact (taylorEquiv x).injective
 have e:=uAYR.kh1
  (f.map mapX) (g.map mapX) (C y) m n
  ((natDegree_map_eq_of_injective inj _).trans fd)
  ((natDegree_map_eq_of_injective inj _).le.trans gd)
 change resultant ((f.map mapX).comp (C (C y)+X)) ((g.map mapX).comp (C (C y)+X)) m n=_
 rw[show C (C y)+X=X+C (C y) by ring]
 change resultant (taylor (C y) (f.map mapX)) (taylor (C y) (g.map mapX)) m n=_
 rw[e,resultant_map_map]
 rfl
theorem kEN (D:ubN) (i:I) (two:D.k i=2) :
  (YKV (BinaryIRSProfile.domain i) (D.y i) D.f1).map (evalRingHom 0)=
   monomial 4 ((D.gj 2).eval (BinaryIRSProfile.domain i)):=by
 set x:=BinaryIRSProfile.domain i
 set y:=D.y i
 let h:=YKV x y D.f1
 have ord (a b:ℕ) (lo:a+b<3):(h.coeff b).coeff a=0:=
  (D.unm i).2 a b (by rw[two];exact lo)
 have rise:(h.coeff 4).eval 0=(D.gj 2).eval x:=by
  dsimp only[h]
  rw[D.u22,Fin.sum_univ_three]
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow]
  norm_num
  simp[ubN.A1sh,ubN.Bsh,ubN.gj,eval_comp]
 have odd:h.coeff 3=0:=by
  dsimp only[h]
  rw[D.u22,Fin.sum_univ_three]
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow]
  norm_num
 have cap:h.natDegree<=4:=(uo8 _ _ _).le.trans D.uhq.le
 apply Polynomial.ext
 intro j
 rw[coeff_map]
 change (h.coeff j).eval 0=(monomial 4 ((D.gj 2).eval x)).coeff j
 by_cases eq:j=4
 ·subst j
  simpa only [coeff_monomial_same] using rise
 rw[coeff_monomial,Finsupp.single_apply,if_neg (Ne.symm eq)]
 by_cases small:j<3
 ·rw[←coeff_zero_eq_eval_zero,ord 0 j (by omega)]
 by_cases e:j=3
 ·rw[e,odd,eval_zero]
 ·rw[coeff_eq_zero_of_natDegree_lt (by omega),eval_zero]
theorem zzp {L:Type*} [Field L] [CharP L 2]
  (f h:Jas L) (x y a:L) (fd:f.natDegree<=5) (hd:h.natDegree=4) (regular:a≠0)
  (ho:JQU (YKV x y h) 3)
  (ko:JQU (corrected (YKV x y f) (YKV x y h)) 5)
  (fibre:(YKV x y h).map (evalRingHom 0)=monomial 4 a) :
  let sf:=YKV x y f
  let sh:=YKV x y h
  ∃ V W:Jas L,
   JQU sh 3/\JQU (corrected sf sh) 5/\¬JQU (corrected sf sh) 6/\
   blow sh=C (X:L[X])^3*V/\blow (corrected sf sh)=C (X:L[X])^5*W/\
   (X:L[X])^11*resultant V W 4 5=(resultant f h 5 4).comp (C x+X):=by
 intro sf sh
 have exactK:=yQJ sf sh a regular fibre ko
 obtain ⟨V,hv⟩:=upL sh 3 ho
 obtain ⟨W,hw⟩:=upL (corrected sf sh) 5 ko
 have degree:sh.natDegree=4:=(uo8 _ _ _).trans hd
 refine ⟨V,W,ho,exactK.1,exactK.2,hv,hw,?_⟩
 have swap:resultant h f 4 5=resultant f h 5 4:=by
  simpa only [show (-1:L[X]) ^ (4*5:ℕ)=1 by norm_num,one_mul] using
   (resultant_comm h f 4 5)
 exact (YS6 sf sh V W degree.le hv hw).trans
  ((kEC h f x y 4 5 hd fd).trans
   (congrArg (fun q:L[X] => q.comp (C x+X)) swap))
end
section
open Polynomial ubi ucn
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
private noncomputable abbrev xrat:RatFunc K:=loc (X:K[X])
private theorem xrat_ne:(xrat:RatFunc K)≠0:=
 fun e => X_ne_zero ((IsFractionRing.injective K[X] (RatFunc K)) (e.trans (map_zero _).symm))
noncomputable local instance:Invertible (xrat:RatFunc K):=invertibleOfNonzero xrat_ne
private noncomputable def reciprocal:K[X]→+*RatFunc K:=
 eval₂RingHom (loc.comp Polynomial.C) (⅟(xrat:RatFunc K))
private theorem inverse_ne:(⅟(xrat:RatFunc K))≠0:=by
 intro h
 have e:=invOf_mul_self (xrat:RatFunc K)
 rw[h,zero_mul] at e
 exact zero_ne_one e
private theorem aG (p:K[X]) :
  p.eval₂ (loc.comp (Polynomial.C:K→+*K[X])) (xrat:RatFunc K)=loc p:=by
 have e:eval₂RingHom (loc.comp (Polynomial.C:K→+*K[X])) (xrat:RatFunc K)=loc:=by
  apply ringHom_ext<;>simp[xrat]
 exact DFunLike.congr_fun e p
private theorem ao (p:K[X]) (d:ℕ) (cap:p.natDegree<=d) :
  loc (p.reflect d)=(xrat:RatFunc K)^d*reciprocal p:=by
 have cap':(p.reflect d).natDegree<=d:=
  natDegree_reflect_le.trans (max_le le_rfl cap)
 have e:=eval₂_reflect_mul_pow (loc.comp (Polynomial.C:K→+*K[X])) (xrat:RatFunc K)
  d (p.reflect d) cap'
 rw[reflect_reflect,aG] at e
 rw[←e,mul_comm]
 rfl
private theorem cancel_pow (n k:ℕ) (h:k<=n) :
  (xrat:RatFunc K)^n*(⅟(xrat:RatFunc K))^k=(xrat:RatFunc K)^(n-k):=by
 conv_lhs => rw[←Nat.sub_add_cancel h,pow_add,mul_assoc,←mul_pow,mul_invOf_self,one_pow,mul_one]
private theorem ap (p:Jas K) (w W:ℕ) (pW:YRw w W p) :
  (YRx w W p).map loc=C ((xrat:RatFunc K)^W)*
   (p.map reciprocal).comp (C ((⅟(xrat:RatFunc K))^w)*X):=by
 apply Polynomial.ext
 intro j
 rw[coeff_map,usI,coeff_C_mul,comp_C_mul_X_coeff,coeff_map]
 by_cases z:p.coeff j=0
 ·simp[z,reflect_zero]
 have bound:=pW j z
 rw[ao _ _ (by omega),←pow_mul]
 calc
  _=(xrat:RatFunc K)^W*(⅟(xrat:RatFunc K))^(w*j)*reciprocal (p.coeff j):=by
   rw[show w*j=j*w by ring,cancel_pow _ _ (by omega)]
  _=_:=by ring
theorem kEE (f h:Jas K) (w W H m n D:ℕ)
  (fW:YRw w W f) (hW:YRw w H h)
  (degree:(resultant f h m n).natDegree<=D)
  (balance:W*n+H*m=D+w*(m*n)) :
  resultant (YRx w W f) (YRx w H h) m n=
   reflect D (resultant f h m n):=by
 apply IsFractionRing.injective K[X] (RatFunc K)
 rw[←resultant_map_map,ap f w W fW,ap h w H hW,
  resultant_C_mul_left,resultant_C_mul_right,
  YRW _ _ m n _ (pow_ne_zero _ inverse_ne),
  resultant_map_map,ao _ _ degree]
 simp only[←pow_mul,←mul_assoc,←pow_add]
 rw[show w*m*n=w*(m*n) by ring,balance,cancel_pow _ _ (by omega)]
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
end ProximityPrize.SubmissionBinaryLower.ucD
section
namespace ProximityPrize.SubmissionBinaryLower.ucD
open Polynomial ubi ucn
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2] [Infinite L]
structure ChartEvents (r:L[X]) (initial:ℕ) where
 entries:List (k9a L)
 distinct:entries.Pairwise (fun x y => x.1≠y.1)
 positive:∀ e∈entries,0< e.2
 nonemptyKey:∀ e∈entries,e.1≠[]
 spend:X^(initial+YRF entries)∣r
 weight_le:∀ j∈entries,j.2<=5
private theorem al (f h:Jas L):resultant h f 4 5=resultant f h 5 4:=by
 simpa only [show (-1:L[X])^(4*5:ℕ)=1 by norm_num,one_mul] using
  (resultant_comm h f 4 5)
private theorem aq (f h:Jas L) (hz:resultant f h 5 4≠0) :
  f≠0/\h≠0:=by
 constructor
 ·intro e
  apply hz
  rw[e,resultant_zero_left]
  simp
 ·intro e
  apply hz
  rw[e,resultant_zero_right]
  simp
theorem kEF (w H:ℕ) (q:Jas L)
  (hit:∃ j,(q.coeff j)≠0/\(q.coeff j).natDegree+j*w=H) :
  residue (YRx w H q)≠0:=by
 obtain ⟨j,hj,e⟩:=hit
 have le:j*w<=H:=by omega
 intro zero
 have key:=congrArg (fun p:L[X] => p.coeff j) zero
 change ((YRx w H q).map (evalRingHom 0)).coeff j=0 at key
 rw[coeff_map,usI] at key
 change (reflect (H-j*w) (q.coeff j)).eval 0=0 at key
 rw[←coeff_zero_eq_eval_zero,coeff_reflect,revAt_le (by omega:0<=H-j*w),Nat.sub_zero,
  show H-j*w=(q.coeff j).natDegree by omega,coeff_natDegree] at key
 exact hj (leadingCoeff_eq_zero.mp key)
theorem kEO (B w W H D:ℕ) (f h:Jas L)
  (wpos:0< w) (balanceW:W=H+(w-1)) (balance:W*4+H*5=D+w*(5*4))
  (fc:f.natDegree<=5) (hc:h.natDegree<=4)
  (fw:YRw w W f) (hw:YRw w H h)
  (rn:resultant f h 5 4≠0) (rd:(resultant f h 5 4).natDegree<=D)
  (prim:residue (YRx w W f)≠0\/residue (YRx w H h)≠0) :
  ∃ E:ChartEvents (reflect D (resultant f h 5 4)) 0,∀ P:L[X],
   P.natDegree<=w->h.eval P≠0->f.eval P=h.eval P*P.derivative →
   H-(h.eval P).natDegree<=B →
   YRA E.entries (reflect w P)=H-(h.eval P).natDegree:=by
 let fInf:=YRx w W f
 let aJ:=YRx w H h
 have en:resultant aJ fInf 4 5=reflect D (resultant f h 5 4):=by
  rw[al]
  exact kEE f h w W H 5 4 D fw hw rd balance
 have nz:resultant fInf aJ 5 4≠0:=by
  rw[←al,en]
  exact fun z => rn (reflect_eq_zero_iff.mp z)
 obtain ⟨fne,aK⟩:=aq _ _ nz
 obtain ⟨E⟩:=YRU B aJ fInf 4 5 (by decide) (by decide)
  ((uuZ w H h).trans hc) ((uuZ w W f).trans fc)
  aK fne prim.symm
 refine ⟨⟨E.events,E.distinct,E.positive,E.nonemptyKey,?_,by simpa using E.weightUpper⟩,?_⟩
 ·simpa only [zero_add,←en] using E.spend
 ·intro P pd hn root b
  have he:aJ.eval (reflect w P)=reflect H (h.eval P):=YRX w H h P pd hw
  have hn':aJ.eval (reflect w P)≠0:=by
   rw[he]
   exact fun z => hn (reflect_eq_zero_iff.mp z)
  have eq:fInf.eval (reflect w P)=aJ.eval (reflect w P)*
    (C (w:L)*reflect w P+X*(reflect w P).derivative):=by
   unfold fInf aJ
   rw[balanceW] at fw ⊢
   exact YS4 w H wpos f h P pd fw hw root
  have er:ulg aJ fInf (reflect w P)=H-(h.eval P).natDegree:=by
   rw[YRZ aJ fInf _ _ hn' eq,he]
   exact uuo _ _ hn (u7G _ _ _ _ pd hw)
  exact (E.earn _ hn' (by rw[er];exact b)).trans er
theorem kEP (B:ℕ) (f h:Jas L) (x y a:L)
  (fc:f.natDegree<=5) (hc:h.natDegree=4) (regular:a≠0)
  (rn:resultant f h 5 4≠0)
  (ho:JQU (YKV x y h) 3)
  (ko:JQU (corrected (YKV x y f) (YKV x y h)) 5)
  (fibre:residue (YKV x y h)=monomial 4 a) :
  ∃ E:ChartEvents (taylor x (resultant f h 5 4)) 11,
   (∀ e∈E.entries,1< e.1.length)/\∀ P:L[X],
   h.eval P≠0->f.eval P=h.eval P*P.derivative->rootMultiplicity x (h.eval P)<=B →
   YRA E.entries (taylor x P)+ (if P.eval x=y then 3 else 0) =
    rootMultiplicity x (h.eval P):=by
 obtain ⟨V,W,_,_,ex,dv,dw,det⟩:=zzp f h x y a fc hc regular ho ko fibre
 have eq:(X:L[X])^11*resultant V W 4 5=taylor x (resultant f h 5 4):=by
  simpa [taylor_apply,add_comm] using det
 have resn:resultant W V 5 4≠0:=by
  intro z
  have t:resultant V W 4 5=0:=(al W V).trans z
  rw[t,mul_zero] at eq
  exact rn ((taylorEquiv x).injective (by simpa using eq.symm))
 obtain ⟨wn,vn⟩:=aq W V resn
 have blow_le (q:Jas L):(blow q).natDegree<=q.natDegree:=
  natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
   rw[blow_coeff,coeff_eq_zero_of_natDegree_lt hj,mul_zero]
 have vD:V.natDegree<=4:=by
  have lh:=(blow_le (YKV x y h)).trans ((uo8 h x y).le.trans hc.le)
  rw[dv,natDegree_mul (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero)) vn,natDegree_pow,natDegree_C,
   mul_zero,zero_add] at lh
  exact lh
 have wD:W.natDegree<=5:=by
  have fw:(corrected (YKV x y f) (YKV x y h)).natDegree<=5:=by
   unfold corrected
   apply (natDegree_add_le _ _).trans
   apply max_le
   ·exact (natDegree_C_mul_le _ _).trans ((uo8 f x y).le.trans fc)
   ·have t:=natDegree_mul_le (p:=(X:Jas L)) (q:=YKV x y h)
    rw[natDegree_X,uo8,hc] at t
    exact t
  have bw:=(blow_le _).trans fw
  rw[dw,natDegree_mul (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero)) wn,natDegree_pow,natDegree_C,
   mul_zero,zero_add] at bw
  exact bw
 have wr:residue W≠0:=uxE _ _ _ ko ex dw
 obtain ⟨R⟩:=YRU B V W 4 5 (by decide) (by decide) vD wD vn wn (Or.inr wr)
 let entries:=R.events.map (fun e => (y::e.1,e.2))
 have pos (e:k9a L) (he:e∈entries):1< e.1.length:=by
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp he
  have len:=List.length_pos_iff.mpr (R.nonemptyKey _ hj)
  simpa only [List.length_cons] using Nat.succ_lt_succ len
 refine ⟨⟨entries,?_,?_,?_,?_,?_⟩,pos,?_⟩
 ·apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun {a b} ne eq => ne (List.cons.inj eq).2) R.distinct
 ·intro e he
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp he
  exact R.positive j hj
 ·intro e he z
  have t:=pos e he
  rw[z,List.length_nil] at t
  omega
 ·change X^(11+YRF entries)∣_
  have e:YRF entries=YRF R.events:=by simp[YRF,entries,List.map_map,Function.comp_def]
  rw[e,pow_add,←eq]
  exact mul_dvd_mul dvd_rfl R.spend
 ·intro j hj
  obtain ⟨e,hm,rfl⟩:=List.mem_map.mp hj
  exact (R.weightUpper e hm).trans (by decide)
 ·intro P hn graph bd
  by_cases fit:P.eval x=y
  ·obtain ⟨U,sec,un,ord⟩:=YS5 f h V W P x y fit graph hn ho ko dv dw
   have cut:ulg V W U<=B:=by omega
   have pp:taylor x P=C y+X*U:=by rw[sec];ring
   change YRA entries (taylor x P)+_=_
   rw[YS0 _ _ _ _ pp,R.earn _ un cut,if_pos fit]
   omega
  ·have fn:(taylor x P).eval 0≠y:=by simpa [taylor_eval] using fit
   have e:YRA entries (taylor x P)=0:=YS3 _ _ _ fn
   rw[e,if_neg fit,zero_add]
   symm
   apply rootMultiplicity_eq_zero
   intro root
   have ev:=unu P h x y
   have H:=congrArg (eval 0) ev
   rw[ute,fibre,eval_monomial,eval_sub,eval_C,taylor_eval,zero_add,taylor_eval,zero_add] at H
   rw[show (h.eval P).eval x=0 from root] at H
   exact (mul_ne_zero regular (pow_ne_zero _ (sub_ne_zero.mpr fit))) H
end ProximityPrize.SubmissionBinaryLower.ucD
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucD
open Polynomial ubi ucn
open scoped Classical BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2]
theorem zzq (f h V W:Jas L) (hd:h.natDegree<=4)
  (hv:blow h=C (X:L[X])^5*V)
  (hw:blow (corrected f h)=C (X:L[X])^7*W) :
  (X:L[X])^29*resultant V W 4 5=resultant h f 4 5:=by
 have r:resultant (blow h) (blow (corrected f h)) 4 5=
   (X:L[X])^(4*5)*resultant h (corrected f h) 4 5:=
  YRW h (corrected f h) 4 5 X X_ne_zero
 rw[hv,hw,←C_pow,←C_pow,resultant_C_mul_left,resultant_C_mul_right,YS2 f h hd] at r
 simp only[←pow_mul,←mul_assoc,←pow_add] at r
 have l:(7*4+5*5:ℕ)=24+29:=by decide
 have rr:(4*5+4:ℕ)=24:=by decide
 have eq:(X:L[X])^24*(X^29*resultant V W 4 5)=X^24*resultant h f 4 5:=by
  simpa only [l,rr,pow_add,mul_assoc] using r
 exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) eq
theorem zzr (m:ℕ) (f h V W:Jas L) (P:L[X]) (x y:L)
  (fit:P.eval x=y) (root:f.eval P=h.eval P*P.derivative)
  (dv:blow (YKV x y h)=C (X:L[X])^m*V)
  (dw:blow (corrected (YKV x y f) (YKV x y h))=C (X:L[X])^(m+2)*W) :
  ∃ U:L[X],X*U=taylor x P-C y/\(X:L[X])^m*V.eval U=taylor x (h.eval P)/\
   V.eval U∣W.eval U:=by
 have first:(taylor x P-C y).eval 0=0:=by simp[taylor_eval,fit]
 obtain ⟨U,u⟩:=X_dvd_iff.mpr (by simpa only [coeff_zero_eq_eval_zero] using first)
 have s1:=congrArg (fun p:Jas L => p.eval U) dv
 have s2:=congrArg (fun p:Jas L => p.eval U) dw
 have e:(C (X:L[X])*X:Jas L).eval U=taylor x P-C y:=by
  rw[eval_mul,eval_C,eval_X]
  exact u.symm
 simp only[blow,coe_compRingHom,eval_comp,e,eval_mul,eval_pow,eval_C,unu] at s1
 simp only[blow,coe_compRingHom,eval_comp,e,eval_mul,eval_pow,eval_C] at s2
 have s2':X*taylor x (f.eval P)+(taylor x P-C y)*taylor x (h.eval P)=X^(m+2)*W.eval U:=by
  unfold corrected at s2
  simpa only [eval_add,eval_mul,eval_C,eval_X,unu] using s2
 rw[root,taylor_mul,taylor_derivative] at s2'
 have rem:X^2∣taylor x P-C y+X*(taylor x P).derivative:=by
  rw[X_pow_dvd_iff]
  intro i hi
  rcases (show i=0\/i=1 by omega) with rfl|rfl
  ·simp[coeff_add,coeff_sub,coeff_X_mul,taylor_coeff_zero,fit]
  ·rw[coeff_add,coeff_sub]
   have e:(X*(taylor x P).derivative).coeff 1=(taylor x P).coeff 1:=by
    rw[mul_comm,show (1:ℕ)=0+1 by decide,coeff_mul_X,coeff_derivative]
    simp
   simp[e,CharTwo.add_self_eq_zero]
 obtain ⟨D,d⟩:=rem
 have w:X^(m+2)*W.eval U=X^(m+2)*(V.eval U*D):=by
  rw[←s2']
  calc
   _=taylor x (h.eval P)*(taylor x P-C y+X*(taylor x P).derivative):=by ring
   _=_:=by rw[s1,d,pow_add];ring
 exact ⟨U,u.symm,s1.symm,⟨D,mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) w⟩⟩
theorem zzs (m:ℕ) (f h V W:Jas L) (P:L[X]) (x y:L)
  (fit:P.eval x=y) (root:f.eval P=h.eval P*P.derivative) (nz:h.eval P≠0)
  (dv:blow (YKV x y h)=C (X:L[X])^m*V)
  (dw:blow (corrected (YKV x y f) (YKV x y h))=C (X:L[X])^(m+2)*W) :
  ∃ U:L[X],X*U=taylor x P-C y/\V.eval U≠0/\
   m+ulg V W U=rootMultiplicity x (h.eval P):=by
 obtain ⟨U,sec,eq,dvd⟩:=zzr m f h V W P x y fit root dv dw
 have vn:V.eval U≠0:=by
  intro h0
  rw[h0,mul_zero] at eq
  exact nz ((taylorEquiv x).injective (by simpa using eq.symm))
 have er (j:ℕ):j<=ulg V W U↔j+m<=rootMultiplicity x (h.eval P):=by
  rw[YRV V W U vn,show j+m=m+j by omega,le_rootMultiplicity_iff nz,
   ←uqU,←eq,pow_add]
  rw[mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)]
  exact ⟨fun ⟨h,_⟩ => h,fun h => ⟨h,h.trans dvd⟩⟩
 have lo:=(er (ulg V W U)).mp le_rfl
 have hi:rootMultiplicity x (h.eval P)<=m+ulg V W U:=by
  by_contra! g
  exact (Nat.not_succ_le_self _) ((er (ulg V W U+1)).mpr (by omega))
 exact ⟨U,sec,vn,by omega⟩
theorem kEQ [Infinite L] (B:ℕ) (f h:Jas L) (x y:L)
  (fc:f.natDegree<=5) (hc:h.natDegree=4)
  (rn:resultant f h 5 4≠0)
  (ho:JQU (YKV x y h) 5)
  (he:¬JQU (YKV x y h) 6)
  (ko:JQU (corrected (YKV x y f) (YKV x y h)) 7) :
  ∃ E:ChartEvents (taylor x (resultant f h 5 4)) 29,
   (∀ e∈E.entries,1< e.1.length)/\∀ P:L[X],
   P.eval x=y->h.eval P≠0->f.eval P=h.eval P*P.derivative →
   rootMultiplicity x (h.eval P)<=B →
   YRA E.entries (taylor x P)+5=rootMultiplicity x (h.eval P):=by
 let sf:=YKV x y f
 let sh:=YKV x y h
 obtain ⟨V,dv⟩:=upL sh 5 ho
 obtain ⟨W,dw⟩:=upL (corrected sf sh) 7 ko
 have hs:sh.natDegree=4:=(uo8 h x y).trans hc
 have resEq:(X:L[X])^29*resultant V W 4 5=taylor x (resultant f h 5 4):=by
  rw[zzq sf sh V W hs.le dv dw]
  change resultant (YKV x y h) (YKV x y f) 4 5=_
  rw[kEC h f x y 4 5 hc fc]
  have sw:resultant h f 4 5=resultant f h 5 4:=by
   simpa only [show (-1:L[X])^(4*5:ℕ)=1 by norm_num,one_mul] using resultant_comm h f 4 5
  rw[sw]
  simp[taylor_apply,add_comm]
 have resn:resultant V W 4 5≠0:=by
  intro z
  rw[z,mul_zero] at resEq
  exact rn ((taylorEquiv x).injective (by simpa using resEq.symm))
 have vn:V≠0:=by
  intro hz
  apply resn
  rw[hz,resultant_zero_left]
  simp
 have wn:W≠0:=by
  intro hz
  apply resn
  rw[hz,resultant_zero_right]
  simp
 have blow_le (q:Jas L):(blow q).natDegree<=q.natDegree:=
  natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
   rw[blow_coeff,coeff_eq_zero_of_natDegree_lt hj,mul_zero]
 have vD:V.natDegree<=4:=by
  have e:=(blow_le sh).trans hs.le
  rw[dv,natDegree_mul (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero)) vn,natDegree_pow,natDegree_C,
   mul_zero,zero_add] at e
  exact e
 have wD:W.natDegree<=5:=by
  have fw:(corrected sf sh).natDegree<=5:=by
   unfold corrected
   apply (natDegree_add_le _ _).trans
   apply max_le
   ·exact (natDegree_C_mul_le _ _).trans ((uo8 f x y).le.trans fc)
   ·have t:=natDegree_mul_le (p:=(X:Jas L)) (q:=sh)
    rw[natDegree_X,hs] at t
    exact t
  have bw:=(blow_le _).trans fw
  rw[dw,natDegree_mul (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero)) wn,natDegree_pow,natDegree_C,
   mul_zero,zero_add] at bw
  exact bw
 have vr:residue V≠0:=uxE _ _ _ ho he dv
 obtain ⟨R⟩:=YRU B V W 4 5 (by decide) (by decide) vD wD vn wn (Or.inl vr)
 let entries:=R.events.map (fun e => (y::e.1,e.2))
 have pos (e:k9a L) (he:e∈entries):1< e.1.length:=by
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp he
  have len:=List.length_pos_iff.mpr (R.nonemptyKey _ hj)
  simpa only [List.length_cons] using Nat.succ_lt_succ len
 refine ⟨⟨entries,?_,?_,?_,?_,?_⟩,pos,?_⟩
 ·apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun {a b} ne eq => ne (List.cons.inj eq).2) R.distinct
 ·intro e he
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp he
  exact R.positive j hj
 ·intro e he z
  have t:=pos e he
  rw[z,List.length_nil] at t
  omega
 ·change X^(29+YRF entries)∣_
  have e:YRF entries=YRF R.events:=by simp[YRF,entries,List.map_map,Function.comp_def]
  rw[e,pow_add,←resEq]
  exact mul_dvd_mul dvd_rfl R.spend
 ·intro j hj
  obtain ⟨e,hm,rfl⟩:=List.mem_map.mp hj
  exact (R.weightUpper e hm).trans (by decide)
 ·intro P fit hn graph bd
  obtain ⟨U,sec,un,ord⟩:=zzs 5 f h V W P x y fit graph hn dv dw
  have cut:ulg V W U<=B:=by omega
  have pp:taylor x P=C y+X*U:=by rw[sec];ring
  change YRA entries (taylor x P)+_=_
  rw[YS0 _ _ _ _ pp,R.earn _ un cut]
  omega
end ProximityPrize.SubmissionBinaryLower.ucD
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucD
open Polynomial ubi ucn
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2]
theorem zzt (p q:Jas L) (m j:ℕ) (jm:j<=m)
  (eq:blow p=C (X:L[X])^m*q) :
  (residue q).coeff j=(p.coeff j).coeff (m-j):=by
 have eqn:=congrArg (fun p:Jas L => p.coeff j) eq
 simp only[blow_coeff,←C_pow,coeff_C_mul] at eqn
 have pows:(X:L[X])^j*(p.coeff j)=(X:L[X])^j*(X^(m-j)*(q.coeff j)):=by
  rw[←mul_assoc,←pow_add,Nat.add_sub_of_le jm]
  exact eqn
 have e:=mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) pows
 have ce:=congrArg (fun q:L[X] => q.coeff (m-j)) e
 have ec:((X:L[X])^(m-j)*q.coeff j).coeff (m-j)=(q.coeff j).coeff 0:=by
  simpa only [zero_add] using coeff_X_pow_mul (q.coeff j) (m-j) 0
 rw[ec] at ce
 rw[residue,coeff_map]
 exact (coeff_zero_eq_eval_zero _).symm.trans ce.symm
theorem kEK (p q:Jas L) (m:ℕ)
  (zero:∀ j,j%2=1->j<=m->(p.coeff j).coeff (m-j)=0)
  (eq:blow p=C (X:L[X])^m*q) :
  ∀ j,j%2=1->(residue q).coeff j=0:=by
 intro j e
 by_cases h:j<=m
 ·rw[zzt p q m j h eq,zero j e h]
 ·exact coeff_eq_zero_of_natDegree_lt ((uzK _ _ _ eq).trans_lt (by omega))
end ProximityPrize.SubmissionBinaryLower.ucD
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucD
open Polynomial ubY ubi ucn
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
theorem kER (D:ubN) (i:I) (j:ℕ) (odd:j%2=1) :
  (YKV (BinaryIRSProfile.domain i) (D.y i) D.f1).coeff j=0:=by
 rw[D.u22,finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro k _
 rw[coeff_C_mul_X_pow,if_neg (by omega)]
theorem kES (D:ubN) (i:I) (a b:ℕ)
  (oa:a%2=1) (ob:b%2=1) :
  ((YKV (BinaryIRSProfile.domain i) (D.y i) D.f0).coeff b).coeff a=0:=by
 rw[D.uwD,finsetSum_coeff,finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro j _
 rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg (by omega),zero_add]
 split_ifs
 ·rw[←expand_eq_comp_X_pow,coeff_expand (by decide:0<2)]
  have no:¬2∣a:=by
   intro d
   have e:=Nat.mod_eq_zero_of_dvd d
   omega
  rw[if_neg no]
 ·simp
end ProximityPrize.SubmissionBinaryLower.ucD
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucD
open Polynomial ubi ubw ucn ubY
open scoped Classical BigOperators
set_option maxHeartbeats 3400000
set_option maxRecDepth 5500
local notation (priority:=high) "X" => Polynomial.X
section Common
variable {L:Type*} [CommRing L] [CharP L 2]
private def weighed (Q:JsD L) (m:ℕ):Prop:=
 ∀ i j,i+2*j< m->JQK Q i j=0
private theorem ak (Q:JsD L):weighed Q 0:=
 fun _ _ h => False.elim (by omega)
private theorem aH {Q:JsD L} {m n:ℕ} (le:m<=n) (h:weighed Q n) :
 weighed Q m:=fun _ _ k => h _ _ (k.trans_le le)
private theorem av {f g:JsD L} {m:ℕ} (hf:weighed f m) (hg:weighed g m) :
  weighed (f+g) m:=by
 intro i j q
 have a:=hf i j q
 have b:=hg i j q
 unfold JQK at a b ⊢
 simp[a,b]
private theorem aj {f g:JsD L} {m n:ℕ} (hf:weighed f m) (hg:weighed g n) :
  weighed (f*g) (m+n):=by
 intro i j q
 unfold JQK
 rw[coeff_mul,udi]
 apply Finset.sum_eq_zero
 intro a ha
 rw[coeff_mul]
 apply Finset.sum_eq_zero
 intro b hb
 have x:=Finset.mem_antidiagonal.mp ha
 have y:=Finset.mem_antidiagonal.mp hb
 by_cases h:a.1+2*b.1< m
 ·have z:=hf a.1 b.1 h
  unfold JQK at z
  rw[z,zero_mul]
 ·have z:=hg a.2 b.2 (by omega)
  unfold JQK at z
  rw[z,mul_zero]
private theorem aw {f:JsD L} {n:ℕ} (h:weighed f n) (m:ℕ) :
  weighed (f^m) (n*m):=by
 induction m with
 | zero => simpa using ak (1:JsD L)
 | succ m ih => simpa only [pow_succ,Nat.mul_succ] using aj ih h
private theorem aA {J:Type*} (s:Finset J) (m:ℕ) (f:J->JsD L)
  (each:∀ j∈s,weighed (f j) m):weighed (∑ j∈s,f j) m:=by
 intro i j ij
 unfold JQK
 rw[finsetSum_coeff,finsetSum_coeff]
 exact Finset.sum_eq_zero fun r hr => each r hr i j ij
private noncomputable def a8:L→+*JsD L:=
 Polynomial.C.comp (Polynomial.C.comp Polynomial.C)
private noncomputable def a9 (x:L):L[X]→+*JsD L:=
 eval₂RingHom a8 (JQF x+JQZ)
private noncomputable def a7 (x y:L):Jas L→+*JsD L:=
 eval₂RingHom (a9 x) (JQF y+(JQY+JQZ*JQX))
private noncomputable def ai (x y:L):Jf9 L→+*JsD L:=
 eval₂RingHom (a7 x y) JQX
private theorem aI (x y:L) {w W:ℕ} (fc:Jsx w W 1->L) :
  expand _ 2 (∑ e,JQF (fc e)*udF x y e.val)=
   ai x y (∑ e,cC (fc e)*ucS e.val):=by
 rw[map_sum,map_sum]
 apply Finset.sum_congr rfl
 intro e _
 have t:(expand (L[X][X]) 2 (JQZ:JsD L))=JQZ^2:=by simp[JQZ]
 have u :
   (expand (L[X][X]) 2 (JQT:JsD L))=(JQY+JQZ*JQX)^2:=by
  unfold JQT
  have z:(2:JsD L)=0:=CharTwo.two_eq_zero
  simp only[map_add,map_mul,map_pow,JQY,JQX,JQZ,expand_C,expand_X]
  linear_combination -(C (Polynomial.X:L[X][X])*X*C (C Polynomial.X))*z
 unfold udF ucS
 simp only[map_mul,map_pow,map_add,u,t,JQZ,JQY,JQX,JQF,expand_C,expand_X]
 simp[ai,a7,a9,a8,cC,cX,cY,cR,JQF,JQX,JQY,JQZ,
  map_mul,map_pow,map_add,CharTwo.add_self_eq_zero]
 have reduction (r s z u v:JsD L) :
   u+(v+r*s)+(z+s)*r=u+z*r+v:=by
  have z:(2:JsD L)=0:=CharTwo.two_eq_zero
  linear_combination r*s*z
 rw[reduction]
 try simp only[CharTwo.add_sq]
 ring_nf
 simp[CharTwo.two_eq_zero]
 ring
private theorem aB (x y:L) (p:Jas L) :
  a7 x y p=a7 0 0 (YKV x y p):=by
 have e₀:a9 x=(a9 0).comp (compRingHom (C x+X)):=by
  ext<;>simp[a9,a8,JQF,JQZ]
 let m:Jas L→+*Jas L:=(compRingHom (C (C y)+X)).comp
  (mapRingHom (compRingHom (C x+X)))
 have e:a7 x y=(a7 0 0).comp m:=by
  ext<;>simp[a7,a9,a8,JQF,JQY,JQZ,JQX,m,Dvd.dvd]
 change a7 x y p=(a7 0 0).comp m p
 rw[e]
end Common
section Field
variable {L:Type*} [Field L] [CharP L 2]
private theorem aC (p:Jas L) (m:ℕ)
  (low:JQU p m):weighed (a7 0 0 p) m:=by
 have wtT:weighed (JQZ:JsD L) 1:=by
  intro i j small
  have hi:i=0:=by omega
  have hj:j=0:=by omega
  subst i
  subst j
  simp[JQK,JQZ]
 have wtW:weighed (JQY:JsD L) 1:=by
  intro i j small
  have hi:i=0:=by omega
  have hj:j=0:=by omega
  subst i
  subst j
  simp[JQK,JQY]
 have wtU:weighed (JQY+JQZ*JQX:JsD L) 1:=
  av wtW (by simpa using aj wtT (ak (JQX:JsD L)))
 rw[p.as_sum_range_C_mul_X_pow,map_sum]
 refine aA _ _ _ (fun j _ => ?_)
 rw[(p.coeff j).as_sum_range_C_mul_X_pow,map_mul]
 have e:a7 0 0 (C (∑ i∈Finset.range ((p.coeff j).natDegree+1),
   C ((p.coeff j).coeff i)*X^i)) =
   ∑ i∈Finset.range ((p.coeff j).natDegree+1),
    JQF ((p.coeff j).coeff i)*JQZ^i:=by
  simp[a7,a9,a8,JQF,map_sum,map_mul,map_pow]
 rw[e,Finset.sum_mul]
 refine aA _ _ _ (fun i _ => ?_)
 by_cases test:m<=i+j
 ·have z:=aj (ak (JQF ((p.coeff j).coeff i)))
   (aw wtT i)
  have z':=aj z (aw wtU j)
  have h:a7 0 0 (X^j:Jas L)=(JQY+JQZ*JQX)^j:=
   by simp[a7,JQF]
  rw[h]
  apply aH test
  simpa only [one_mul,zero_add] using z'
 ·have zero:(p.coeff j).coeff i=0:=low i j (by omega)
  rw[zero]
  simp[JQF,zero_mul,weighed,JQK]
theorem kEI (x y:L) {w W k:ℕ} (fc:Jsx w W 1->L)
  (f h:Jas L)
  (shape:(∑ e,cC (fc e)*ucS e.val)=(C f+C h*X:Jf9 L))
  (fo:JQU (YKV x y f) (2*k+1))
  (ho:JQU (YKV x y h) (2*k+1)) :
  JsG (∑ e,JQF (fc e)*udF x y e.val) (k+1):=by
 let A:= ∑ e,JQF (fc e)*udF x y e.val
 have relation:expand (L[X][X]) 2 A=a7 x y f+a7 x y h*JQX:=by
  have e:=aI x y fc
  rw[shape,map_add,map_mul] at e
  simpa [A,ai] using e
 have e:weighed (expand (L[X][X]) 2 A) (2*k+1):=by
  rw[relation,aB x y f,aB x y h]
  apply av (aC _ _ fo)
  simpa using aj (aC _ _ ho) (ak (JQX:JsD L))
 intro i j small
 have z:=e (2*i) j (by omega)
 unfold JQK at z ⊢
 change ((expand (L[X][X]) 2 A).coeff (2*i)).coeff j=0 at z
 rw[coeff_expand_mul' (by decide:0<2)] at z
 exact z
end Field
end ProximityPrize.SubmissionBinaryLower.ucD
end
namespace ProximityPrize.SubmissionBinaryLower.ucD
section
open Polynomial ubY ubi ucn
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2800000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
theorem zzu (D:ubN) (i:I) :
  ((YKV (BinaryIRSProfile.domain i) (D.y i) D.f1).coeff 4).coeff 1 =
   ((YKV (BinaryIRSProfile.domain i) (D.y i) D.f0).coeff 5).coeff 0:=by
 rw[D.u22,D.uwD,Fin.sum_univ_three,Fin.sum_univ_three]
 simp only[Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow]
 norm_num
 have one (p:K[X]):(X*p).coeff 1=p.coeff 0:=by
  simpa only [Nat.zero_add] using (coeff_X_mul p 0)
 have even (p:K[X]):(p.comp (X^2)).coeff 1=0:=by
  rw[←expand_eq_comp_X_pow,coeff_expand (by decide:0<2)]
  simp
 exact even _
theorem kET (D:ubN) (i:I) (three:D.k i=3)
  (nz:((YKV (BinaryIRSProfile.domain i) (D.y i) D.f0).coeff 5).coeff 0≠0) :
  let f:=YKV (BinaryIRSProfile.domain i) (D.y i) D.f0
  let h:=YKV (BinaryIRSProfile.domain i) (D.y i) D.f1
  JQU h 5/\¬JQU h 6/\JQU (corrected f h) 7:=by
 refine ⟨?_,?_,?_⟩
 ·intro u v b
  exact (D.unm i).2 u v (by rw[three];exact b)
 ·intro ord
  exact nz ((zzu D i).symm.trans (ord 1 4 (by decide)))
 ·simpa only [three,show (2*3+1:ℕ)=7 by decide] using zzj D i
end
section
open Polynomial ubi ubw ucn ubY
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucZ ucz ueP udD
open ubx (linePow)
open scoped Classical BigOperators
set_option maxHeartbeats 2600000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
theorem urd {M:Type*} [Field M] [CharP M 2] (p:Jas M) (x y:M) :
  residue (YKV x y p)=taylor y (p.map (evalRingHom x)):=by
 unfold residue YKV
 rw[Polynomial.map_comp,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,Polynomial.map_map]
 have eq:(evalRingHom (0:M)).comp (compRingHom (C x+X))=evalRingHom x:=by
  apply RingHom.ext
  intro q
  change (q.comp (C x+X)).eval 0=q.eval x
  simp[eval_comp]
 rw[eq]
 simp[taylor_apply,add_comm]
theorem kEU (D:ubN) (i:I)
  (shape:D.F=(C D.f0+C D.f1*X:Jf9 K))
  (exactContact:¬JsG
   (∑ e,JQF (D.f_coord e)*udF (BinaryIRSProfile.domain i) (D.y i) e.val) (D.k i+1))
  (pos:0< D.k i) :
  let f:=YKV (BinaryIRSProfile.domain i) (D.y i) D.f0
  let h:=YKV (BinaryIRSProfile.domain i) (D.y i) D.f1
  ∃ m,(m=2*D.k i-1\/m=2*D.k i)/\JQU f m/\JQU h m/\
   (¬JQU f (m+1)\/¬JQU h (m+1)):=by
 intro f h
 have g:=D.unm i
 have ff:JQU f (2*D.k i-1):=g.1
 have hh:JQU h (2*D.k i-1):=g.2
 have gshape:(∑ e,cC (D.f_coord e)*ucS e.val)=
   (C D.f0+C D.f1*X:Jf9 K):=by
  rw[←shape,ubN.F]
 by_cases v:JQU f (2*D.k i)/\JQU h (2*D.k i)
 ·refine ⟨2*D.k i,Or.inr rfl,v.1,v.2,?_⟩
  by_contra! high
  exact exactContact (kEI (BinaryIRSProfile.domain i) (D.y i)
   D.f_coord D.f0 D.f1 gshape high.1 high.2)
 ·refine ⟨2*D.k i-1,Or.inl rfl,ff,hh,?_⟩
  have e:2*D.k i-1+1=2*D.k i:=by omega
  rwa [e,←not_and_or]
