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
local notation "Tri" => BiPoly (Polynomial K)
noncomputable def fibre (x:K):Tri:=C (Polynomial.X-C (C x))
noncomputable def locator (x:I ↪ K)(S:Finset I)(b:ℕ):Tri:=∏ i∈S,(fibre (x i))^(2*b)
lemma fibre_ne (x:K):fibre x≠0:=C_ne_zero.mpr (X_sub_C_ne_zero _)
lemma loc_ne (x:I ↪ K)(S:Finset I)(b:ℕ):locator x S b≠0 :=
 Finset.prod_ne_zero_iff.mpr fun i _=>pow_ne_zero _ (fibre_ne (x i))
lemma factored (x:I ↪ K)(S:Finset I)(b:ℕ)(p:Tri)(d:p≠0)(c:∀ i∈S,fibre (x i)^(2*b)∣p) :
  ∃ q:Tri,q≠0/\p=locator x S b*q:=by
 have h:locator x S b∣p:=by
  apply Finset.prod_dvd_of_coprime
  .intro i _ j _ hne
   have e:IsUnit (x i-x j):=(sub_ne_zero.mpr (x.injective.ne hne)).isUnit;have a:IsUnit (C (x i)-C (x j)):=by rw[<-map_sub];exact e.map C
   exact ((isCoprime_X_sub_C_of_isUnit_sub a).map C).pow
  .exact c
 obtain ⟨q,eq⟩:=h;exact ⟨q,fun hz=>d (by rw[eq,hz,mul_zero]),eq⟩
lemma weight_C (w:ℕ)(p:(Polynomial K)[X])(a:p≠0) :
  ubm (C p) w=p.natDegree:=by
 unfold ubm;rw[support_C a];simp
private lemma weight_one (w:ℕ):ubm (1:Tri) w=0:=by rw[show (1:Tri)=C (1:(Polynomial K)[X]) by simp,weight_C _ _ one_ne_zero,natDegree_one]
lemma uD1Z (x:K)(w:ℕ):ubm (fibre x) w=1:=by unfold fibre;rw[weight_C _ _ (X_sub_C_ne_zero _),natDegree_X_sub_C]
lemma uAQC (x:I ↪ K)(S:Finset I)(b w:ℕ) :
  ubm (locator x S b) w=2*b*S.card:=by
 classical
 induction S using Finset.induction_on with
 | empty=>simp[locator,weight_one]
 | insert i S hi ih =>
  rw[Finset.card_insert_of_notMem hi,Nat.mul_add,Nat.mul_one];change ubm (∏ j∈insert i S,fibre (x j)^(2*b)) w=_;rw[Finset.prod_insert hi];change ubm (fibre (x i)^(2*b)*locator x S b) w=_;rw[uwM _ _ _ (pow_ne_zero _ (fibre_ne _)) (loc_ne x S b)]
  have a (n:ℕ):ubm (fibre (x i)^n) w=n:=by
   induction n with
   | zero=>simp[weight_one]
   | succ n h=>rw[pow_succ,uwM _ _ _ (pow_ne_zero _ (fibre_ne _)) (fibre_ne _),h,uD1Z]
  rw[a];change 2*b+ubm (locator x S b) w=_
  rw[ih,add_comm]
lemma uCC0 (x z:K)(P:K[X]):BCHKSSubstitutionVanish.triEval (fibre x) z P=Polynomial.X-C x:=by
 rw[<-uiw.uAP2];simp[fibre,uiw.triEvalHom]
lemma curve_ne (x:I ↪ K)(S:Finset I)(b:ℕ)(z:K)(P:K[X]) :
  BCHKSSubstitutionVanish.triEval (locator x S b) z P≠0:=by
 rw[<-uiw.uAP2];simp only[locator,map_prod,map_pow]
 exact Finset.prod_ne_zero_iff.mpr (fun i _=>pow_ne_zero _ (by
  rw[uiw.uAP2,uCC0];exact X_sub_C_ne_zero _))
lemma u8K (p l r:Tri)(c:p≠0)(b:p=l*r)(H:ℕ)(d:∀ j a,((p.coeff j).coeff a).natDegree<= H) :
  ∀ j a,((r.coeff j).coeff a).natDegree<= H:=by
 have f:l≠0:=fun hz=>c (by rw[b,hz,zero_mul])
 have g:r≠0:=fun hz=>c (by rw[b,hz,mul_zero])
 have i:mixed 0 (C p)<= H:=by
  rw[ujW];intro k j a hn
  by_cases hz:k=0
  .subst k;simpa using d j a
  .simp[coeff_C,hz] at hn
 have h:mixed 0 (C p)=mixed 0 (C l:ContactPoly (Polynomial K))+mixed 0 (C r):=by
  rw[b,map_mul,mixed_mul 0 (C_ne_zero.mpr f) (C_ne_zero.mpr g)]
 have e:mixed 0 (C r)<= H:=by omega
 intro j a;by_cases hz:(r.coeff j).coeff a=0
 .simp[hz]
 .have hn:(((C r:ContactPoly (Polynomial K)).coeff 0).coeff j).coeff a≠0:=by simpa using hz
  simpa using (ujW 0 H (C r)).mp e 0 j a hn
end ProximityPrize.SubmissionBinaryLower.umc
end
section
namespace ProximityPrize.SubmissionBinaryLower.up3
open Polynomial ubi ucq umc ucV
open scoped Classical
set_option maxHeartbeats 1500000
variable {K I:Type*} [Field K] [CharP K 2] [DecidableEq I]
lemma fibre_ord (a x:K)(y:K[X]):lineOrd (fibre a) x y<=(if a=x then 1 else 0):=by
 by_cases h:a=x
 .subst a;rw[if_pos rfl]
  by_contra bad
  have b:=(ordGE_iff (fibre_ne x) x y 2).mpr (by omega) 1 0 (by decide)
  change (((uiq x y (fibre x)).coeff 0).coeff 1)=0 at b
  have he:uiq x y (fibre x)=C (Polynomial.X:Polynomial (Polynomial K)):=by
   unfold fibre;rw[map_sub,map_sub,uAUh,u7h,<-map_sub,add_sub_cancel_right]
  simp[he] at b
 .rw[if_neg h]
  have ne:evalXAt (fibre a) x≠0:=by
   have c:x-a≠0:=sub_ne_zero.mpr (Ne.symm h);simpa [fibre,evalXAt,<-map_sub] using c
  exact (uAh0 x y ne).trans_eq (natDegree_C _)
lemma ord_le (x:I ↪ K)(S:Finset I)(b:ℕ)(i:I)(y:K[X]) :
  lineOrd (locator x S b) (x i) y <= if i∈S then 2*b else 0:=by
 classical
 induction S using Finset.induction_on with
 | empty =>
  have h:=uAF7 (fibre_ne (x i)) (x i) y 0;simpa [locator,h] using le_of_eq h
 | insert j S hj ih =>
  have d:locator x (insert j S) b=fibre (x j)^(2*b)*locator x S b:=by simp[locator,hj]
  rw[d,u7g (pow_ne_zero _ (fibre_ne _)) (loc_ne x S b),uAF7 (fibre_ne _)];have h:=fibre_ord (x j) (x i) y
  by_cases a:j=i
  .subst j
   simp only[ite_true] at h;simp only[hj,ite_false] at ih;rw[if_pos (Finset.mem_insert_self _ _)];have e:=Nat.mul_le_mul_left (2*b) h;omega
  .have c:=x.injective.ne a
   rw[if_neg c] at h;rw[show lineOrd (fibre (x j)) (x i) y=0 by omega,Nat.mul_zero,Nat.zero_add]
   simpa [Finset.mem_insert,Ne.symm a] using ih
lemma uAWp (x:I ↪ K)(S:Finset I)(b:ℕ)(i:I)(y:K[X])(p r:BiPoly (Polynomial K))(c:r≠0)(a:p=locator x S b*r) :
  lineOrd p (x i) y<=(if i∈S then 2*b else 0)+lineOrd r (x i) y:=by
 rw[a,u7g (loc_ne x S b) c];exact Nat.add_le_add_right (ord_le x S b i y) _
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
lemma point (m d k:ℕ)(a:d<= m) :
  2*(mult m d k:ℤ)+(d:ℤ)*charge k=2*(m:ℤ)+3*d:=by
 have h:min k 3<=3:=Nat.min_le_right _ _;unfold mult charge
 push_cast [Nat.cast_sub a,Nat.cast_sub h]
 ring
lemma root_load {I:Type*}(S:Finset I)(k:I -> ℕ)(m d A W:ℕ)(a f:ℤ)(e:d<= m)(h:A<= S.card)(j:f<= a-∑ i∈S,charge (k i))(g:(W:ℤ)<(2*(m:ℤ)+3*d)*A-d*(a-f)) :
  (W:ℤ)+2*(m-d:ℕ)*((S.card:ℤ)-A)<∑ i∈S,(2*(mult m d (k i):ℤ)):=by
 have b:=Finset.sum_congr (s₁:=S) rfl (fun i _=>point m d (k i) e)
 simp only[Finset.sum_add_distrib,<-Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at b;have c:(0:ℤ)<= d:=by positivity
 have extra:(0:ℤ)<=(S.card:ℤ)-A:=sub_nonneg.mpr (by exact_mod_cast h)
 rw[Nat.cast_sub e];rw[<-Finset.mul_sum];nlinarith only[b,g,mul_le_mul_of_nonneg_left j c,mul_nonneg c extra]
lemma residual {I:Type*}(S:Finset I)(k:I -> ℕ)(m d s A W:ℕ)(a b f:ℤ)(l:d<= m)(h:A<= S.card)(n:b<= a-∑ i∈S,charge (k i))(ug:a-∑ i∈S,charge (k i)<= f)(g:(W:ℤ)<(2*(m:ℤ)+3*d)*A-d*(a-b))(L:I -> ℤ)(j:∀ i∈S,2*(mult m d (k i):ℤ)+(s:ℤ)*charge (k i)<= L i) :
  (W:ℤ)+s*a-(∑ i∈S,L i)+2*(m-d:ℕ)*((S.card:ℤ)-A)<= s*f:=by
 have e:=root_load S k m d A W a b l h n g;have c:=Finset.sum_le_sum j;simp only[Finset.sum_add_distrib,<-Finset.mul_sum] at c e;nlinarith only[c,e,mul_le_mul_of_nonneg_left ug (Int.natCast_nonneg s)]
lemma uDIQ {K I:Type*} [Field K](x:I ↪ K)(S:Finset I)(k:I -> ℕ)(m d A W:ℕ)(a b:ℤ)(o:d<= m)(c:A<= S.card)(r:b<= a-∑ i∈S,charge (k i))(f:(W:ℤ)<(2*(m:ℤ)+3*d)*A-d*(a-b))(p:K[X])(deg:p.natDegree<= W)(n:∀ i∈S,((Polynomial.X:K[X])-C (x i))^(2*mult m d (k i))∣p):p=0:=by
 classical
 have l:(∏ i∈S,((Polynomial.X:K[X])-C (x i))^(2*mult m d (k i)))∣p:=by
  apply Finset.prod_dvd_of_coprime
  .intro i _ j _ hij
   apply IsCoprime.pow
   exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
    (sub_ne_zero.mpr (fun he=>hij (x.injective he))))
  .exact n
 by_contra ne
 have h:=(natDegree_le_of_dvd l ne).trans deg;rw[natDegree_prod _ _ (fun i _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at h
 simp only[natDegree_pow,natDegree_X_sub_C,mul_one] at h;have g:=root_load S k m d A W a b o c r f;have e:(0:ℤ)<=(S.card:ℤ)-A:=sub_nonneg.mpr (by exact_mod_cast c)
 have q:(∑ i∈S,2*(mult m d (k i):ℤ))<= W:=by exact_mod_cast h
 nlinarith only[q,g,mul_nonneg (Int.natCast_nonneg (m-d)) e]
end ProximityPrize.SubmissionBinaryLower.BinaryWeightedMultiplicity
end
section
namespace ProximityPrize.SubmissionBinaryLower.BinaryWeightedMultiplicity
open Polynomial ubi ubw ucq ucU
open ucz uck ucK uf8
open ubt urK BCHKSSubstitutionVanish ucV ucT.Weighted
open scoped BigOperators
set_option maxHeartbeats 2200000
lemma uBEs {K:Type} [Field K] [CharP K 2] {I:Type*} [Fintype I]
  {w W WF s q H T m d A:ℕ}(hw:1< w)(hs:1<= s)(height:H<= T)(hd:d<= m)(x:I ↪ K)(y:I -> K[X])(hy:∀ i,(y i).natDegree<= q)(k:I -> ℕ)(c:KerDIdx w WF 1 -> K[X])(F:ContactPoly (Polynomial K))(f:F=∑ e,cC (c e)*ucS e.1)(ad:wdeg w F=WF)(hF:mixed q F=H)(l:F.natDegree=1)(al:contactDeriv F=0)(aa:Irreducible F)(ah:Irreducible (liftCRat F))(ab:∀ i,twOrdGE (localized (x i) (y i) c) (k i))(ac:∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) c) a b≠0)(af:q*(W/(w-1))<= T-H+1)(r:∀ i,q*(s+2*mult m d (k i))<= T-H+1)(n:(∑ i,(localSize (mult m d (k i)) s q T-localSize (mult m d (k i)-k i) (s-1) q (T-H))) <
   sourceSize w W s q T-sourceSize w (W-WF) (s-1) q (T-H))(a g o:ℤ)(t:(W:ℤ)<(2*(m:ℤ)+3*d)*A-d*(a-g)) :
  ∃ G:ContactPoly (Polynomial K),let R:=resultant F G 1 s
   R≠0/\wdeg w G<= W/\mixed q G<= T /\
   (∀ i,2*(mult m d (k i):ℤ)+(s:ℤ)*charge (k i)<= lineOrd R (x i) (y i)) /\
   ∀ (z:K) (P:K[X]) (S:Finset I),P.natDegree<= w -> A<= S.card ->
    (∀ i∈S,P.eval (x i)=(y i).eval z) -> evalContact (ubu F z) P=0 ->
    g<= a-∑ i∈S,charge (k i) -> a-∑ i∈S,charge (k i)<= o ->
    triEval R z P=0 /\
    (W:ℤ)+s*a-(∑ i∈S,(lineOrd R (x i) (y i):ℤ))+2*(m-d:ℕ)*((S.card:ℤ)-A)<= s*o:=by
 classical
 let mi i:=mult m d (k i);have loc i:=u7k (mi i) s q T ((r i).trans (by omega:T-H+1<= T+1))
 have ai i:=u7k (mi i-k i) (s-1) q (T-H)
  ((Nat.mul_le_mul_left q (by dsimp[mi];omega:s-1+2*(mi i-k i)<= s+2*mult m d (k i))).trans (r i))
 have ag:=u25 w W s q T hw (by omega)
 have ae:=u25 w (W-WF) (s-1) q (T-H) hw
  ((Nat.mul_le_mul_left q (Nat.div_le_div_right (Nat.sub_le W WF))).trans af)
 have aj:(∑ i,Fintype.card (Seeds (mi i) s q T))+
   Fintype.card (Slots w (W-WF) (s-1) q (T-H)) <
   Fintype.card (Slots w W s q T)+(∑ i,Fintype.card (Seeds (mi i-k i) (s-1) q (T-H))):=by
  change (∑ i,(localSize (mi i) s q T-localSize (mi i-k i) (s-1) q (T-H)))<_ at n
  simp_rw[<-loc,<-ai] at n
  rw[<-ag,<-ae,Finset.sum_sub_distrib] at n;apply Int.ofNat_lt.mp
  push_cast
  omega
 obtain ⟨u,v,_,_,proper,primary,_,gS,gW,gT⟩:=uACr.interpolate
  (β:=Fin 0) (ε:=Fin 0) (by omega:0< w) hs height mi k x y hy c F f hF.le aa
  (by omega:0< F.natDegree) al ah ab ac 0 (fun z _=>funext fun j=>Fin.elim0 j)
  (by simpa only [ad,hF,l,Fintype.card_fin,add_zero] using aj)
 rw[l] at proper;let G:=source q T u;let R:=resultant F G 1 s;have ak:F.coeff 1≠0:=by rw[<-l,coeff_natDegree];exact leadingCoeff_ne_zero.mpr aa.ne_zero
 have p i:2*(mi i:ℤ)+(s:ℤ)*charge (k i)<=(lineOrd R (x i) (y i):ℤ):=by
  have h:=uCSq (by omega:0< w) hs (x i) (y i) c (decode (width q T) u)
   (decode (localWidth q (T-H)) (v i)) (f ▸ ak) (ab i) (primary i) (f ▸ proper)
  have hc:charge (k i)<=2*(k i:ℤ)-1:=by unfold charge;omega
  change _<=(lineOrd (resultant F G 1 s) (x i) (y i):ℤ);rw[f];dsimp only at h;change _<=(lineOrd (resultant (∑ e,cC (c e)*ucS e.1) (source q T u) 1 s) (x i) (y i):ℤ) at h ⊢;linarith only[h,mul_le_mul_of_nonneg_left hc (Int.natCast_nonneg s)]
 refine ⟨G,proper,gW,gT,p,?_⟩;intro z P S deg count agree onF lower upper;have bound:=uy6 w W (by omega) (ubu G z) P deg (uzR w W G gW z)
 have zero:=uDIQ x S k m d A W a g hd count lower t _ bound (fun i mem =>
  fitted (x i) (y i) z P c (decode (width q T) u) _ _ (primary i) (f ▸ onF) (agree i mem))
 exact ⟨uxP F G 1 s l.le gS (by omega) z P onF zero,
  residual S k m d s A W a g o hd count lower upper t _ (fun i _=>p i)⟩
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
local notation (priority := high) "X" => Polynomial.X
noncomputable def planeIndices {D:ubN}(S:ubh D):Finset I :=
 Finset.univ.filter S.isU0
lemma uAoi {D:ubN}(S:ubh D) :
  S.R.natDegree+S.Q2.natDegree<=2*D.W_F-5*wY+1:=by
 have g:=D.hWF_lo
 by_cases a:S.R=0
 .have e:=S.uAnA
  rw[a,natDegree_zero];omega
 have h20:=S.uCZC;have h21:=S.uCZD;have h10:=S.uCZB
 have d:S.R^2*S.Q2.comp (X^2)=(S.R*S.M20.comp (X^2))^2+
   (S.R*S.M21.comp (X^2))*(S.R*S.M10.comp (X^2)):=by
  simp only[ubh.Q2,add_comp,mul_comp,pow_comp];ring
 have b:=natDegree_pow_le_of_le 2 h20
 have c:((S.R*S.M21.comp (X^2))*(S.R*S.M10.comp (X^2))).natDegree<=2*(2*D.W_F-5*wY+1) :=
  natDegree_mul_le.trans (by omega)
 have deg:(S.R^2*S.Q2.comp (X^2)).natDegree<=2*(2*D.W_F-5*wY+1):=by
  rw[d];exact (natDegree_add_le _ _).trans (max_le b c)
 have f:S.Q2.comp (X^2)≠0:=fun z=>S.ut9 ((uhb _).mp z)
 rw[natDegree_mul (pow_ne_zero _ a) f,natDegree_pow,ujX] at deg;omega
lemma uvu {D:ubN}(S:ubh D) {i:I}(a:i∈planeIndices S) :
  S.R.eval (BinaryIRSProfile.domain i)=
   (S.p.comp (X^2)).eval (BinaryIRSProfile.domain i)*D.y i:=by
 have h:S.isU0 i:=(Finset.mem_filter.mp a).2;unfold ubh.isU0 ubh.U_eval at h;rw[eval_comp,eval_pow,eval_X];have e:=CharTwo.add_self_eq_zero (S.p.eval (BinaryIRSProfile.domain i^2)*D.y i);linear_combination h-e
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
local notation (priority := high) "X" => Polynomial.X
private lemma uCSP {w W s:ℕ}(x y:K)(a:KerDIdx w W s-> K) :
  mapCPoly Polynomial.C (∑ e,locC (a e)*udF x y e.val)=
   ∑ e,locC (C (a e))*udF (C x) (C y) e.val:=by
 rw[map_sum];apply Finset.sum_congr rfl;intro e _
 simp[mapCPoly,udF,locC,locT,locW,locR,localU,
  Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X]
private lemma uCSQ {w W s m:ℕ}(x y:K)(a:KerDIdx w W s-> K)(h:twOrdGE (∑ e,locC (a e)*udF x y e.val) m) :
  twOrdGE (∑ e,locC (C (a e))*udF (C x) (C y) e.val) m:=by
 rw[<-uCSP];intro i j ij;unfold twCoeff at *;simp only[mapCPoly,coe_mapRingHom,coeff_map];have e:=h i j ij;unfold twCoeff at e;rw[e,Polynomial.map_zero]
lemma uAiO {R S:Type*} [CommRing R] [CommRing S](ι:R→+*S)(x y:R)(p:BiPoly R) :
  (shiftBi x y p).map (mapRingHom ι)=shiftBi (ι x) (ι y) (p.map (mapRingHom ι)):=by
 unfold shiftBi
 rw[Polynomial.map_comp,Polynomial.map_map,Polynomial.map_map,Polynomial.map_add,
  Polynomial.map_C,Polynomial.map_X,coe_mapRingHom,Polynomial.map_C]
 have a:(mapRingHom ι).comp (compRingHom (C x+X))=
   (compRingHom (C (ι x)+X)).comp (mapRingHom ι):=by
  apply RingHom.ext;intro q;change (q.comp (C x+X)).map ι=(q.map ι).comp (C (ι x)+X);rw[Polynomial.map_comp,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X]
 rw[a]
private lemma uA29 (p:BiPoly K)(x y:K) :
  lineShift (p.map (mapRingHom Polynomial.C)) x (C y)=
   (shiftBi x y p).map (mapRingHom Polynomial.C):=by
 rw[uAiO,<-u0S];unfold uiq shiftBi;simp only[RingHom.comp_apply,coe_mapRingHom,coe_compRingHom];rw[Polynomial.map_comp,Polynomial.map_add,Polynomial.map_X,Polynomial.map_C];simp only[coe_compRingHom,C_comp,add_comm]
lemma uAsT (D:ubN)(i:I) :
  OrdinaryOrder (corrected (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0)
   (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1)) (2*D.k i+1):=by
 let x:=BinaryIRSProfile.domain i;let y:=D.y i;let c (e:KerDIdx wY D.W_F 1):=C (D.f_coord e);have f:=uCSQ x y D.f_coord (D.hvan i);have q:=uApr (k:=D.k i) D.hwY_pos x (C y) c f
 have d:(∑ e,cC (c e)*ucS e.val)=cLiftZ D.F:=by
  unfold ubN.F;exact (uz7 D.f_coord).symm
 rw[d] at q;dsimp only at q
 have f0:((cLiftZ D.F).coeff 0)=D.f0.map (mapRingHom Polynomial.C):=by
  unfold cLiftZ ubN.f0;simp only[coeff_map,coe_mapRingHom]
 have f1:((cLiftZ D.F).coeff 1)=D.f1.map (mapRingHom Polynomial.C):=by
  unfold cLiftZ ubN.f1;simp only[coeff_map,coe_mapRingHom]
 rw[f0,f1,uA29,uA29] at q;let p:=corrected (shiftBi x y D.f0) (shiftBi x y D.f1)
 have e:p.map (mapRingHom (Polynomial.C:K→+*K[X])) =
   X*((shiftBi x y D.f1).map (mapRingHom Polynomial.C))+
    C (X:(Polynomial K)[X])*((shiftBi x y D.f0).map (mapRingHom Polynomial.C)):=by
  simp[p,corrected,Polynomial.map_add,Polynomial.map_C,Polynomial.map_mul,Polynomial.map_X,add_comm]
 intro a b ab;have h:=q a b (by simpa using ab)
 rw[<-e,coeff_map,Polynomial.coe_mapRingHom,coeff_map] at h;exact C_injective (h.trans C_0.symm)
lemma uBhz (D:ubN)(i:I)(a:D.k i=2) :
  OrdinaryOrder (corrected (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0)
   (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1)) 5:=by
 simpa only [a,show (2*2+1:ℕ)=5 by decide] using uAsT D i
lemma uo8 {R:Type*} [CommRing R](p:BiPoly R)(x y:R) :
  (shiftBi x y p).natDegree=p.natDegree:=by
 let f:R[X]→+*R[X]:=compRingHom (C x+X)
 have injective:Function.Injective f:=by
  have e:(⇑f:R[X]-> R[X])=taylor x:=by
   funext p;simp[f,taylor_apply,add_comm]
  rw[e];exact (taylorEquiv x).injective
 change ((p.map f).comp (C (C y)+X)).natDegree=p.natDegree;rw[add_comm];exact (natDegree_taylor (p.map f) (C y)).trans (natDegree_map_eq_of_injective injective _)
lemma uAHx {R:Type*} [CommRing R](f g:BiPoly R)(x y:R)(m n:ℕ)(c:f.natDegree=m)(d:g.natDegree<= n) :
  resultant (shiftBi x y f) (shiftBi x y g) m n=(resultant f g m n).comp (C x+X):=by
 let a:R[X]→+*R[X]:=compRingHom (C x+X)
 have b:Function.Injective a:=by
  have e:(⇑a:R[X]-> R[X])=taylor x:=by
   funext p;simp[a,taylor_apply,add_comm]
  rw[e];exact (taylorEquiv x).injective
 have e:=uAYR.uBNz
  (f.map a) (g.map a) (C y) m n
  ((natDegree_map_eq_of_injective b _).trans c)
  ((natDegree_map_eq_of_injective b _).le.trans d)
 change resultant ((f.map a).comp (C (C y)+X)) ((g.map a).comp (C (C y)+X)) m n=_;rw[show C (C y)+X=X+C (C y) by ring]
 change resultant (taylor (C y) (f.map a)) (taylor (C y) (g.map a)) m n=_;rw[e,resultant_map_map]
 rfl
lemma uCak (D:ubN)(i:I)(g:D.k i=2) :
  (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1).map (evalRingHom 0)=
   monomial 4 ((D.gj 2).eval (BinaryIRSProfile.domain i)):=by
 set x:=BinaryIRSProfile.domain i
 set y:=D.y i
 let h:=shiftBi x y D.f1
 have f (a b:ℕ) (lo:a+b<3):(h.coeff b).coeff a=0 :=
  (D.unm i).2 a b (by rw[g];exact lo)
 have c:(h.coeff 4).eval 0=(D.gj 2).eval x:=by
  dsimp only[h];rw[D.u22,Fin.sum_univ_three];simp only[Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow];norm_num;simp[ubN.A1sh,ubN.Bsh,ubN.gj,eval_comp]
 have d:h.coeff 3=0:=by
  dsimp only[h];rw[D.u22,Fin.sum_univ_three];simp only[Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow];norm_num
 have cap:h.natDegree<=4:=(uo8 _ _ _).le.trans D.uhq.le;apply Polynomial.ext;intro j;rw[coeff_map];change (h.coeff j).eval 0=(monomial 4 ((D.gj 2).eval x)).coeff j
 by_cases l:j=4
 .subst j
  simpa only [coeff_monomial_same] using c
 rw[coeff_monomial,Finsupp.single_apply,if_neg (Ne.symm l)]
 by_cases m:j<3
 .rw[<-coeff_zero_eq_eval_zero,f 0 j (by omega)]
 by_cases e:j=3
 .rw[e,d,eval_zero]
 .rw[coeff_eq_zero_of_natDegree_lt (by omega),eval_zero]
lemma uCcn {L:Type*} [Field L] [CharP L 2](f h:BiPoly L)(x y a:L)(m:f.natDegree<=5)(d:h.natDegree=4)(i:a≠0)(e:OrdinaryOrder (shiftBi x y h) 3)(g:OrdinaryOrder (corrected (shiftBi x y f) (shiftBi x y h)) 5)(k:(shiftBi x y h).map (evalRingHom 0)=monomial 4 a) :
  let b:=shiftBi x y f;let sh:=shiftBi x y h
  ∃ V W:BiPoly L,
   OrdinaryOrder sh 3/\OrdinaryOrder (corrected b sh) 5/\¬OrdinaryOrder (corrected b sh) 6 /\
   blow sh=C (X:L[X])^3*V/\blow (corrected b sh)=C (X:L[X])^5*W /\
   (X:L[X])^11*resultant V W 4 5=(resultant f h 5 4).comp (C x+X):=by
 intro b sh;have c:=uBhx b sh a i k g;obtain ⟨V,hv⟩:=upL sh 3 e;obtain ⟨W,hw⟩:=upL (corrected b sh) 5 g;have j:sh.natDegree=4:=(uo8 _ _ _).trans d;refine ⟨V,W,e,c.1,c.2,hv,hw,?_⟩
 have l:resultant h f 4 5=resultant f h 5 4:=by
  simpa only [show (-1:L[X]) ^ (4*5:ℕ)=1 by norm_num,one_mul] using
   (resultant_comm h f 4 5)
 exact (uDHA b sh V W j.le hv hw).trans
  ((uAHx h f x y 4 5 d m).trans
   (congrArg (fun q:L[X]=>q.comp (C x+X)) l))
end
section
open Polynomial ubi ucn
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
end
section
open Polynomial ubi
open scoped Classical BigOperators
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K]
private noncomputable abbrev loc:K[X]→+* RatFunc K:=algebraMap _ _
private noncomputable abbrev xrat:RatFunc K:=loc (X:K[X])
private lemma xrat_ne:(xrat:RatFunc K)≠0 :=
 fun e=>X_ne_zero ((IsFractionRing.injective K[X] (RatFunc K)) (e.trans (map_zero _).symm))
noncomputable local instance:Invertible (xrat:RatFunc K):=invertibleOfNonzero xrat_ne
private noncomputable def reciprocal:K[X]→+*RatFunc K :=
 eval₂RingHom (loc.comp Polynomial.C) (⅟(xrat:RatFunc K))
private lemma inverse_ne:(⅟(xrat:RatFunc K))≠0:=by
 intro h;have e:=invOf_mul_self (xrat:RatFunc K);rw[h,zero_mul] at e;exact zero_ne_one e
private theorem uCA5 (p:K[X]) :
  p.eval₂ (loc.comp (Polynomial.C:K→+*K[X])) (xrat:RatFunc K)=loc p:=by
 have e:eval₂RingHom (loc.comp (Polynomial.C:K→+*K[X])) (xrat:RatFunc K)=loc:=by
  apply ringHom_ext<;>simp[xrat]
 exact DFunLike.congr_fun e p
private theorem uA3z (p:K[X]) (d:ℕ) (cap:p.natDegree<= d) :
  loc (p.reflect d)=(xrat:RatFunc K)^d*reciprocal p:=by
 have cap':(p.reflect d).natDegree<= d :=
  natDegree_reflect_le.trans (max_le le_rfl cap)
 have e:=eval₂_reflect_mul_pow (loc.comp (Polynomial.C:K→+*K[X])) (xrat:RatFunc K)
  d (p.reflect d) cap'
 rw[reflect_reflect,uCA5] at e
 rw[<-e,mul_comm]
 rfl
private lemma cancel_pow (n k:ℕ)(h:k<= n) :
  (xrat:RatFunc K)^n*(⅟(xrat:RatFunc K))^k=(xrat:RatFunc K)^(n-k):=by
 conv_lhs=>rw[<-Nat.sub_add_cancel h,pow_add,mul_assoc,<-mul_pow,mul_invOf_self,one_pow,mul_one]
private lemma uAz9 (p:BiPoly K)(w W:ℕ)(a:WeightedCap w W p) :
  (infinityChart w W p).map loc=C ((xrat:RatFunc K)^W)*
   (p.map reciprocal).comp (C ((⅟(xrat:RatFunc K))^w)*X):=by
 apply Polynomial.ext
 intro j
 rw[coeff_map,usI,coeff_C_mul,comp_C_mul_X_coeff,coeff_map]
 by_cases z:p.coeff j=0
 .simp[z,reflect_zero]
 have bound:=a j z
 rw[uA3z _ _ (by omega),<-pow_mul]
 calc
  _=(xrat:RatFunc K)^W*(⅟(xrat:RatFunc K))^(w*j)*reciprocal (p.coeff j):=by
   rw[show w*j=j*w by ring,cancel_pow _ _ (by omega)]
  _=_:=by ring
lemma uAUR (f h:BiPoly K)(w W H m n D:ℕ)(c:WeightedCap w W f)(d:WeightedCap w H h)(b:(resultant f h m n).natDegree<= D)(a:W*n+H*m=D+w*(m*n)) :
  resultant (infinityChart w W f) (infinityChart w H h) m n=
   reflect D (resultant f h m n):=by
 apply IsFractionRing.injective K[X] (RatFunc K)
 rw[<-resultant_map_map,uAz9 f w W c,uAz9 h w H d,
  resultant_C_mul_left,resultant_C_mul_right,
  uAWr _ _ m n _ (pow_ne_zero _ inverse_ne),
  resultant_map_map,uA3z _ _ b]
 simp only[<-pow_mul,<-mul_assoc,<-pow_add];rw[show w*m*n=w*(m*n) by ring,a,cancel_pow _ _ (by omega)]
 simp only[Nat.add_sub_cancel]
end
section
open Polynomial
open scoped Classical BigOperators
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]
end
end ProximityPrize.SubmissionBinaryLower.ucD
section
namespace ProximityPrize.SubmissionBinaryLower.ucD
open Polynomial ubi ucn
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2] [Infinite L]
structure ChartEvents (r:L[X])(initial:ℕ) where
 entries:List (Event L)
 distinct:entries.Pairwise (fun x y=>x.1≠y.1)
 positive:∀ e∈entries,0< e.2
 nonemptyKey:∀ e∈entries,e.1≠[]
 spend:X^(initial+eventCost entries)∣r
 weight_le:∀ j∈entries,j.2<=5
private lemma uAlK (f h:BiPoly L):resultant h f 4 5=resultant f h 5 4:=by
 simpa only [show (-1:L[X])^(4*5:ℕ)=1 by norm_num,one_mul] using
  (resultant_comm h f 4 5)
private lemma uBAB (f h:BiPoly L)(a:resultant f h 5 4≠0) :
  f≠0/\h≠0:=by
 constructor
 .intro e
  apply a;rw[e,resultant_zero_left];simp
 .intro e
  apply a;rw[e,resultant_zero_right];simp
lemma uAUQ (w H:ℕ)(q:BiPoly L)(c:∃ j,(q.coeff j)≠0/\(q.coeff j).natDegree+j*w=H) :
  residue (infinityChart w H q)≠0:=by
 obtain ⟨j,hj,e⟩:=c;have d:j*w<= H:=by omega
 intro b;have a:=congrArg (fun p:L[X]=>p.coeff j) b
 change ((infinityChart w H q).map (evalRingHom 0)).coeff j=0 at a;rw[coeff_map,usI] at a;change (reflect (H-j*w) (q.coeff j)).eval 0=0 at a
 rw[<-coeff_zero_eq_eval_zero,coeff_reflect,revAt_le (by omega:0<= H-j*w),Nat.sub_zero,
  show H-j*w=(q.coeff j).natDegree by omega,coeff_natDegree] at a
 exact hj (leadingCoeff_eq_zero.mp a)
lemma uCOM (B w W H D:ℕ)(f h:BiPoly L)(l:0< w)(i:W=H+(w-1))(j:W*4+H*5=D+w*(5*4))(m:f.natDegree<=5)(n:h.natDegree<=4)(e:WeightedCap w W f)(d:WeightedCap w H h)(q:resultant f h 5 4≠0)(p:(resultant f h 5 4).natDegree<= D)(k:residue (infinityChart w W f)≠0\/residue (infinityChart w H h)≠0) :
  ∃ E:ChartEvents (reflect D (resultant f h 5 4)) 0,∀ P:L[X],
   P.natDegree<= w -> h.eval P≠0 -> f.eval P=h.eval P*P.derivative ->
   H-(h.eval P).natDegree<= B ->
   eventReward E.entries (reflect w P)=H-(h.eval P).natDegree:=by
 let c:=infinityChart w W f;let a:=infinityChart w H h
 have en:resultant a c 4 5=reflect D (resultant f h 5 4):=by
  rw[uAlK];exact uAUR f h w W H 5 4 D e d p j
 have o:resultant c a 5 4≠0:=by
  rw[<-uAlK,en];exact fun z=>q (reflect_eq_zero_iff.mp z)
 obtain ⟨fne,hne⟩:=uBAB _ _ o
 obtain ⟨E⟩:=uAUo B a c 4 5 (by decide) (by decide)
  ((uuZ w H h).trans n) ((uuZ w W f).trans m)
  hne fne k.symm
 refine ⟨⟨E.events,E.distinct,E.positive,E.nonemptyKey,?_,by simpa using E.weightUpper⟩,?_⟩
 .simpa only [zero_add,<-en] using E.spend
 .intro P pd hn root b
  have he:a.eval (reflect w P)=reflect H (h.eval P):=uAhP w H h P pd d
  have g:a.eval (reflect w P)≠0:=by
   rw[he];exact fun z=>hn (reflect_eq_zero_iff.mp z)
  have eq:c.eval (reflect w P)=a.eval (reflect w P)*
    (C (w:L)*reflect w P+X*(reflect w P).derivative):=by
   unfold c a;rw[i] at e ⊢;exact uCOL w H l f h P pd e d root
  have er:ulg a c (reflect w P)=H-(h.eval P).natDegree:=by
   rw[uAg3 a c _ _ g eq,he];exact uuo _ _ hn (u7G _ _ _ _ pd d)
  exact (E.earn _ g (by rw[er];exact b)).trans er
lemma uCDZ (B:ℕ)(f h:BiPoly L)(x y a:L)(r:f.natDegree<=5)(g:h.natDegree=4)(l:a≠0)(rn:resultant f h 5 4≠0)(s:OrdinaryOrder (shiftBi x y h) 3)(i:OrdinaryOrder (corrected (shiftBi x y f) (shiftBi x y h)) 5)(m:residue (shiftBi x y h)=monomial 4 a) :
  ∃ E:ChartEvents (taylor x (resultant f h 5 4)) 11,
   (∀ e∈E.entries,1< e.1.length)/\∀ P:L[X],
   h.eval P≠0 -> f.eval P=h.eval P*P.derivative -> rootMultiplicity x (h.eval P)<= B ->
   eventReward E.entries (taylor x P)+ (if P.eval x=y then 3 else 0) =
    rootMultiplicity x (h.eval P):=by
 obtain ⟨V,W,_,_,ex,dv,dw,det⟩:=uCcn f h x y a r g l s i m
 have d:(X:L[X])^11*resultant V W 4 5=taylor x (resultant f h 5 4):=by
  simpa [taylor_apply,add_comm] using det
 have w:resultant W V 5 4≠0:=by
  intro z;have t:resultant V W 4 5=0:=(uAlK W V).trans z;rw[t,mul_zero] at d;exact rn ((taylorEquiv x).injective (by simpa using d.symm))
 obtain ⟨wn,vn⟩:=uBAB W V w
 have k (q:BiPoly L):(blow q).natDegree<= q.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun j hj=>by
   rw[blow_coeff,coeff_eq_zero_of_natDegree_lt hj,mul_zero]
 have vD:V.natDegree<=4:=by
  have v:=(k (shiftBi x y h)).trans ((uo8 h x y).le.trans g.le)
  rw[dv,natDegree_mul (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero)) vn,natDegree_pow,natDegree_C,
   mul_zero,zero_add] at v
  exact v
 have wD:W.natDegree<=5:=by
  have fw:(corrected (shiftBi x y f) (shiftBi x y h)).natDegree<=5:=by
   unfold corrected;apply (natDegree_add_le _ _).trans;apply max_le
   .exact (natDegree_C_mul_le _ _).trans ((uo8 f x y).le.trans r)
   .have t:=natDegree_mul_le (p:=(X:BiPoly L)) (q:=shiftBi x y h)
    rw[natDegree_X,uo8,g] at t;exact t
  have o:=(k _).trans fw
  rw[dw,natDegree_mul (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero)) wn,natDegree_pow,natDegree_C,
   mul_zero,zero_add] at o
  exact o
 have wr:residue W≠0:=uxE _ _ _ i ex dw;obtain ⟨R⟩:=uAUo B V W 4 5 (by decide) (by decide) vD wD vn wn (Or.inr wr)
 let entries:=R.events.map (fun e=>(y::e.1,e.2))
 have n (e:Event L) (he:e∈entries):1< e.1.length:=by
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp he;have len:=List.length_pos_iff.mpr (R.nonemptyKey _ hj);simpa only [List.length_cons] using Nat.succ_lt_succ len
 refine ⟨⟨entries,?_,?_,?_,?_,?_⟩,n,?_⟩
 .apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun {a b} ne d=>ne (List.cons.inj d).2) R.distinct
 .intro e he
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp he;exact R.positive j hj
 .intro e he z
  have t:=n e he;rw[z,List.length_nil] at t;omega
 .change X^(11+eventCost entries)∣_
  have e:eventCost entries=eventCost R.events:=by simp[eventCost,entries,List.map_map,Function.comp_def]
  rw[e,pow_add,<-d];exact mul_dvd_mul dvd_rfl R.spend
 .intro j hj
  obtain ⟨e,hm,rfl⟩:=List.mem_map.mp hj;exact (R.weightUpper e hm).trans (by decide)
 .intro P hn graph bd
  by_cases c:P.eval x=y
  .obtain ⟨U,sec,un,ord⟩:=uDHB f h V W P x y c graph hn s i dv dw
   have cut:ulg V W U<= B:=by omega
   have pp:taylor x P=C y+X*U:=by rw[sec];ring
   change eventReward entries (taylor x P)+_=_;rw[uBB9 _ _ _ _ pp,R.earn _ un cut,if_pos c];omega
  .have fn:(taylor x P).eval 0≠y:=by simpa [taylor_eval] using c
   have e:eventReward entries (taylor x P)=0:=uC8r _ _ _ fn;rw[e,if_neg c,zero_add]
   symm
   apply rootMultiplicity_eq_zero;intro root;have ev:=unu P h x y;have H:=congrArg (eval 0) ev;rw[ute,m,eval_monomial,eval_sub,eval_C,taylor_eval,zero_add,taylor_eval,zero_add] at H;rw[show (h.eval P).eval x=0 from root] at H;exact (mul_ne_zero l (pow_ne_zero _ (sub_ne_zero.mpr c))) H
end ProximityPrize.SubmissionBinaryLower.ucD
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucD
open Polynomial ubi ucn
open scoped Classical BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2]
lemma uDie (f h V W:BiPoly L)(b:h.natDegree<=4)(c:blow h=C (X:L[X])^5*V)(d:blow (corrected f h)=C (X:L[X])^7*W) :
  (X:L[X])^29*resultant V W 4 5=resultant h f 4 5:=by
 have r:resultant (blow h) (blow (corrected f h)) 4 5=
   (X:L[X])^(4*5)*resultant h (corrected f h) 4 5 :=
  uAWr h (corrected f h) 4 5 X X_ne_zero
 rw[c,d,<-C_pow,<-C_pow,resultant_C_mul_left,resultant_C_mul_right,uAsU f h b] at r;simp only[<-pow_mul,<-mul_assoc,<-pow_add] at r;have l:(7*4+5*5:ℕ)=24+29:=by decide
 have rr:(4*5+4:ℕ)=24:=by decide
 have a:(X:L[X])^24*(X^29*resultant V W 4 5)=X^24*resultant h f 4 5:=by
  simpa only [l,rr,pow_add,mul_assoc] using r
 exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) a
lemma uDAo (m:ℕ)(f h V W:BiPoly L)(P:L[X])(x y:L)(c:P.eval x=y)(k:f.eval P=h.eval P*P.derivative)(l:blow (shiftBi x y h)=C (X:L[X])^m*V)(n:blow (corrected (shiftBi x y f) (shiftBi x y h))=C (X:L[X])^(m+2)*W) :
  ∃ U:L[X],X*U=taylor x P-C y/\(X:L[X])^m*V.eval U=taylor x (h.eval P) /\
   V.eval U∣W.eval U:=by
 have j:(taylor x P-C y).eval 0=0:=by simp[taylor_eval,c]
 obtain ⟨U,u⟩:=X_dvd_iff.mpr (by simpa only [coeff_zero_eq_eval_zero] using j)
 have a:=congrArg (fun p:BiPoly L=>p.eval U) l
 have b:=congrArg (fun p:BiPoly L=>p.eval U) n
 have e:(C (X:L[X])*X:BiPoly L).eval U=taylor x P-C y:=by
  rw[eval_mul,eval_C,eval_X]
  exact u.symm
 simp only[blow,coe_compRingHom,eval_comp,e,eval_mul,eval_pow,eval_C,unu] at a
 simp only[blow,coe_compRingHom,eval_comp,e,eval_mul,eval_pow,eval_C] at b
 have g:X*taylor x (f.eval P)+(taylor x P-C y)*taylor x (h.eval P)=X^(m+2)*W.eval U:=by
  unfold corrected at b
  simpa only [eval_add,eval_mul,eval_C,eval_X,unu] using b
 rw[k,taylor_mul,taylor_derivative] at g
 have rem:X^2∣taylor x P-C y+X*(taylor x P).derivative:=by
  rw[X_pow_dvd_iff]
  intro i hi
  rcases (show i=0\/i=1 by omega) with rfl|rfl
  .simp[coeff_add,coeff_sub,coeff_X_mul,taylor_coeff_zero,c]
  .rw[coeff_add,coeff_sub]
   have e:(X*(taylor x P).derivative).coeff 1=(taylor x P).coeff 1:=by
    rw[mul_comm,show (1:ℕ)=0+1 by decide,coeff_mul_X,coeff_derivative]
    simp
   simp[e,CharTwo.add_self_eq_zero]
 obtain ⟨D,d⟩:=rem
 have w:X^(m+2)*W.eval U=X^(m+2)*(V.eval U*D):=by
  rw[<-g]
  calc
   _=taylor x (h.eval P)*(taylor x P-C y+X*(taylor x P).derivative):=by ring
   _=_:=by rw[a,d,pow_add];ring
 exact ⟨U,u.symm,a.symm,⟨D,mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) w⟩⟩
lemma uDAp (m:ℕ)(f h V W:BiPoly L)(P:L[X])(x y:L)(d:P.eval x=y)(c:f.eval P=h.eval P*P.derivative)(a:h.eval P≠0)(e:blow (shiftBi x y h)=C (X:L[X])^m*V)(i:blow (corrected (shiftBi x y f) (shiftBi x y h))=C (X:L[X])^(m+2)*W) :
  ∃ U:L[X],X*U=taylor x P-C y/\V.eval U≠0 /\
   m+ulg V W U=rootMultiplicity x (h.eval P):=by
 obtain ⟨U,sec,eq,dvd⟩:=uDAo m f h V W P x y d c e i
 have b:V.eval U≠0:=by
  intro h0;rw[h0,mul_zero] at eq;exact a ((taylorEquiv x).injective (by simpa using eq.symm))
 have er (j:ℕ):j<= ulg V W U↔j+m<= rootMultiplicity x (h.eval P):=by
  rw[uASl V W U b,show j+m=m+j by omega,le_rootMultiplicity_iff a,
   <-uqU,<-eq,pow_add]
  rw[mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)];exact ⟨fun ⟨h,_⟩=>h,fun h=>⟨h,h.trans dvd⟩⟩
 have lo:=(er (ulg V W U)).mp le_rfl
 have hi:rootMultiplicity x (h.eval P)<= m+ulg V W U:=by
  by_contra! g
  exact (Nat.not_succ_le_self _) ((er (ulg V W U+1)).mpr (by omega))
 exact ⟨U,sec,b,by omega⟩
lemma uCDa [Infinite L](B:ℕ)(f h:BiPoly L)(x y:L)(r:f.natDegree<=5)(s:h.natDegree=4)(rn:resultant f h 5 4≠0)(v:OrdinaryOrder (shiftBi x y h) 5)(c:¬OrdinaryOrder (shiftBi x y h) 6)(ko:OrdinaryOrder (corrected (shiftBi x y f) (shiftBi x y h)) 7) :
  ∃ E:ChartEvents (taylor x (resultant f h 5 4)) 29,
   (∀ e∈E.entries,1< e.1.length)/\∀ P:L[X],
   P.eval x=y -> h.eval P≠0 -> f.eval P=h.eval P*P.derivative ->
   rootMultiplicity x (h.eval P)<= B ->
   eventReward E.entries (taylor x P)+5=rootMultiplicity x (h.eval P):=by
 let k:=shiftBi x y f;let sh:=shiftBi x y h;obtain ⟨V,dv⟩:=upL sh 5 v;obtain ⟨W,dw⟩:=upL (corrected k sh) 7 ko;have g:sh.natDegree=4:=(uo8 h x y).trans s
 have d:(X:L[X])^29*resultant V W 4 5=taylor x (resultant f h 5 4):=by
  rw[uDie k sh V W g.le dv dw];change resultant (shiftBi x y h) (shiftBi x y f) 4 5=_;rw[uAHx h f x y 4 5 s r]
  have sw:resultant h f 4 5=resultant f h 5 4:=by
   simpa only [show (-1:L[X])^(4*5:ℕ)=1 by norm_num,one_mul] using resultant_comm h f 4 5
  rw[sw];simp[taylor_apply,add_comm]
 have m:resultant V W 4 5≠0:=by
  intro z;rw[z,mul_zero] at d;exact rn ((taylorEquiv x).injective (by simpa using d.symm))
 have w:V≠0:=by
  intro i;apply m;rw[i,resultant_zero_left];simp
 have wn:W≠0:=by
  intro i;apply m;rw[i,resultant_zero_right];simp
 have l (q:BiPoly L):(blow q).natDegree<= q.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun j hj=>by
   rw[blow_coeff,coeff_eq_zero_of_natDegree_lt hj,mul_zero]
 have vD:V.natDegree<=4:=by
  have e:=(l sh).trans g.le
  rw[dv,natDegree_mul (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero)) w,natDegree_pow,natDegree_C,
   mul_zero,zero_add] at e
  exact e
 have wD:W.natDegree<=5:=by
  have fw:(corrected k sh).natDegree<=5:=by
   unfold corrected;apply (natDegree_add_le _ _).trans;apply max_le
   .exact (natDegree_C_mul_le _ _).trans ((uo8 f x y).le.trans r)
   .have t:=natDegree_mul_le (p:=(X:BiPoly L)) (q:=sh)
    rw[natDegree_X,g] at t;exact t
  have o:=(l _).trans fw
  rw[dw,natDegree_mul (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero)) wn,natDegree_pow,natDegree_C,
   mul_zero,zero_add] at o
  exact o
 have vr:residue V≠0:=uxE _ _ _ v c dv;obtain ⟨R⟩:=uAUo B V W 4 5 (by decide) (by decide) vD wD w wn (Or.inl vr)
 let entries:=R.events.map (fun e=>(y::e.1,e.2))
 have n (e:Event L) (c:e∈entries):1< e.1.length:=by
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp c;have len:=List.length_pos_iff.mpr (R.nonemptyKey _ hj);simpa only [List.length_cons] using Nat.succ_lt_succ len
 refine ⟨⟨entries,?_,?_,?_,?_,?_⟩,n,?_⟩
 .apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun {a b} ne eq=>ne (List.cons.inj eq).2) R.distinct
 .intro e c
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp c;exact R.positive j hj
 .intro e c z
  have t:=n e c;rw[z,List.length_nil] at t;omega
 .change X^(29+eventCost entries)∣_
  have e:eventCost entries=eventCost R.events:=by simp[eventCost,entries,List.map_map,Function.comp_def]
  rw[e,pow_add,<-d];exact mul_dvd_mul dvd_rfl R.spend
 .intro j hj
  obtain ⟨e,hm,rfl⟩:=List.mem_map.mp hj;exact (R.weightUpper e hm).trans (by decide)
 .intro P fit hn graph bd
  obtain ⟨U,sec,un,ord⟩:=uDAp 5 f h V W P x y fit graph hn dv dw;have cut:ulg V W U<= B:=by omega
  have pp:taylor x P=C y+X*U:=by rw[sec];ring
  change eventReward entries (taylor x P)+_=_;rw[uBB9 _ _ _ _ pp,R.earn _ un cut];omega
end ProximityPrize.SubmissionBinaryLower.ucD
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucD
open Polynomial ubi ucn
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
local notation (priority := high) "X" => Polynomial.X
variable {L:Type*} [Field L] [CharP L 2]
lemma uDHd (p q:BiPoly L)(m j:ℕ)(f:j<= m)(d:blow p=C (X:L[X])^m*q) :
  (residue q).coeff j=(p.coeff j).coeff (m-j):=by
 have a:=congrArg (fun p:BiPoly L=>p.coeff j) d
 simp only[blow_coeff,<-C_pow,coeff_C_mul] at a
 have b:(X:L[X])^j*(p.coeff j)=(X:L[X])^j*(X^(m-j)*(q.coeff j)):=by
  rw[<-mul_assoc,<-pow_add,Nat.add_sub_of_le f];exact a
 have e:=mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) b;have ce:=congrArg (fun q:L[X]=>q.coeff (m-j)) e
 have c:((X:L[X])^(m-j)*q.coeff j).coeff (m-j)=(q.coeff j).coeff 0:=by
  simpa only [zero_add] using coeff_X_pow_mul (q.coeff j) (m-j) 0
 rw[c] at ce;rw[residue,coeff_map];exact (coeff_zero_eq_eval_zero _).symm.trans ce.symm
lemma uBEp (p q:BiPoly L)(m:ℕ)(b:∀ j,j%2=1 -> j<= m -> (p.coeff j).coeff (m-j)=0)(a:blow p=C (X:L[X])^m*q) :
  ∀ j,j%2=1 -> (residue q).coeff j=0:=by
 intro j e
 by_cases h:j<= m
 .rw[uDHd p q m j h a,b j e h]
 .exact coeff_eq_zero_of_natDegree_lt ((uzK _ _ _ a).trans_lt (by omega))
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
lemma uCah (D:ubN)(i:I)(j:ℕ)(a:j%2=1) :
  (shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1).coeff j=0:=by
 rw[D.u22,finsetSum_coeff];apply Finset.sum_eq_zero;intro k _;rw[coeff_C_mul_X_pow,if_neg (by omega)]
lemma uCag (D:ubN)(i:I)(a b:ℕ)(c:a%2=1)(f:b%2=1) :
  ((shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0).coeff b).coeff a=0:=by
 rw[D.uwD,finsetSum_coeff,finsetSum_coeff];apply Finset.sum_eq_zero;intro j _;rw[coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,if_neg (by omega),zero_add]
 split_ifs
 .rw[<-expand_eq_comp_X_pow,coeff_expand (by decide:0<2)]
  have no:¬2∣a:=by
   intro d;have e:=Nat.mod_eq_zero_of_dvd d;omega
  rw[if_neg no]
 .simp
end ProximityPrize.SubmissionBinaryLower.ucD
end
section
namespace ProximityPrize.SubmissionBinaryLower.ucD
open Polynomial ubi ubw ucn ubY
open scoped Classical BigOperators
set_option maxHeartbeats 3400000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
section Common
variable {L:Type*} [CommRing L] [CharP L 2]
private def weighed (Q:LocalPoly L)(m:ℕ):Prop :=
 ∀ i j,i+2*j< m -> twCoeff Q i j=0
private lemma uAX5 (Q:LocalPoly L):weighed Q 0 :=
 fun _ _ h=>False.elim (by omega)
private lemma uD1H {Q:LocalPoly L} {m n:ℕ}(a:m<= n)(h:weighed Q n) :
  weighed Q m:=fun _ _ k=>h _ _ (k.trans_le a)
private lemma uBQA {f g:LocalPoly L} {m:ℕ}(c:weighed f m)(d:weighed g m) :
  weighed (f+g) m:=by
 intro i j q;have a:=c i j q;have b:=d i j q;unfold twCoeff at a b ⊢;simp[a,b]
private lemma uAQB {f g:LocalPoly L} {m n:ℕ}(c:weighed f m)(d:weighed g n) :
  weighed (f*g) (m+n):=by
 intro i j q;unfold twCoeff;rw[coeff_mul,udi];apply Finset.sum_eq_zero;intro a ha;rw[coeff_mul];apply Finset.sum_eq_zero;intro b hb;have x:=Finset.mem_antidiagonal.mp ha;have y:=Finset.mem_antidiagonal.mp hb
 by_cases h:a.1+2*b.1< m
 .have z:=c a.1 b.1 h
  unfold twCoeff at z;rw[z,zero_mul]
 .have z:=d a.2 b.2 (by omega)
  unfold twCoeff at z;rw[z,mul_zero]
private lemma uBQB {f:LocalPoly L} {n:ℕ}(h:weighed f n)(m:ℕ) :
  weighed (f^m) (n*m):=by
 induction m with
 | zero=>simpa using uAX5 (1:LocalPoly L)
 | succ m ih=>simpa only [pow_succ,Nat.mul_succ] using uAQB ih h
private lemma uBQC {J:Type*}(s:Finset J)(m:ℕ)(f:J-> LocalPoly L)(a:∀ j∈s,weighed (f j) m):weighed (∑ j∈s,f j) m:=by
 intro i j ij;unfold twCoeff;rw[finsetSum_coeff,finsetSum_coeff];exact Finset.sum_eq_zero fun r hr=>a r hr i j ij
private noncomputable def locScalar:L→+*LocalPoly L :=
 Polynomial.C.comp (Polynomial.C.comp Polynomial.C)
private noncomputable def locBase (x:L):L[X]→+*LocalPoly L :=
 eval₂RingHom locScalar (locC x+locT)
private noncomputable def locBi (x y:L):BiPoly L→+*LocalPoly L :=
 eval₂RingHom (locBase x) (locC y+(locW+locT*locR))
private noncomputable def locContact (x y:L):ContactPoly L→+*LocalPoly L :=
 eval₂RingHom (locBi x y) locR
private lemma uCTc (x y:L) {w W:ℕ}(a:KerDIdx w W 1-> L) :
  expand _ 2 (∑ e,locC (a e)*udF x y e.val)=
   locContact x y (∑ e,cC (a e)*ucS e.val):=by
 rw[map_sum,map_sum];apply Finset.sum_congr rfl;intro e _;have t:(expand (L[X][X]) 2 (locT:LocalPoly L))=locT^2:=by simp[locT]
 have u :
   (expand (L[X][X]) 2 (localU:LocalPoly L))=(locW+locT*locR)^2:=by
  unfold localU;have z:(2:LocalPoly L)=0:=CharTwo.two_eq_zero;simp only[map_add,map_mul,map_pow,locW,locR,locT,expand_C,expand_X];linear_combination -(C (Polynomial.X:L[X][X])*X*C (C Polynomial.X))*z
 unfold udF ucS;simp only[map_mul,map_pow,map_add,u,t,locT,locW,locR,locC,expand_C,expand_X]
 simp[locContact,locBi,locBase,locScalar,cC,cX,cY,cR,locC,locR,locW,locT,
  map_mul,map_pow,map_add,CharTwo.add_self_eq_zero]
 have b (r s z u v:LocalPoly L) :
   u+(v+r*s)+(z+s)*r=u+z*r+v:=by
  have z:(2:LocalPoly L)=0:=CharTwo.two_eq_zero;linear_combination r*s*z
 rw[b]
 try simp only[CharTwo.add_sq]
 ring_nf
 simp[CharTwo.two_eq_zero];ring
private lemma uA3U (x y:L)(p:BiPoly L) :
  locBi x y p=locBi 0 0 (shiftBi x y p):=by
 have a:locBase x=(locBase 0).comp (compRingHom (C x+X)):=by
  ext<;>simp[locBase,locScalar,locC,locT]
 let m:BiPoly L→+*BiPoly L:=(compRingHom (C (C y)+X)).comp
  (mapRingHom (compRingHom (C x+X)))
 have e:locBi x y=(locBi 0 0).comp m:=by
  ext<;>simp[locBi,locBase,locScalar,locC,locW,locT,locR,m,Dvd.dvd]
 change locBi x y p=(locBi 0 0).comp m p;rw[e]
end Common
section Field
variable {L:Type*} [Field L] [CharP L 2]
private lemma uA3T (p:BiPoly L)(m:ℕ)(b:OrdinaryOrder p m):weighed (locBi 0 0 p) m:=by
 have a:weighed (locT:LocalPoly L) 1:=by
  intro i j small;have f:i=0:=by omega
  have g:j=0:=by omega
  subst i;subst j;simp[twCoeff,locT]
 have d:weighed (locW:LocalPoly L) 1:=by
  intro i j small;have f:i=0:=by omega
  have g:j=0:=by omega
  subst i;subst j;simp[twCoeff,locW]
 have c:weighed (locW+locT*locR:LocalPoly L) 1 :=
  uBQA d (by simpa using uAQB a (uAX5 (locR:LocalPoly L)))
 rw[p.as_sum_range_C_mul_X_pow,map_sum];refine uBQC _ _ _ (fun j _=>?_)
 rw[(p.coeff j).as_sum_range_C_mul_X_pow,map_mul]
 have e:locBi 0 0 (C (∑ i∈Finset.range ((p.coeff j).natDegree+1),
   C ((p.coeff j).coeff i)*X^i)) =
   ∑ i∈Finset.range ((p.coeff j).natDegree+1),
    locC ((p.coeff j).coeff i)*locT^i:=by
  simp[locBi,locBase,locScalar,locC,map_sum,map_mul,map_pow]
 rw[e,Finset.sum_mul];refine uBQC _ _ _ (fun i _=>?_)
 by_cases test:m <= i+j
 .have z:=uAQB (uAX5 (locC ((p.coeff j).coeff i)))
   (uBQB a i)
  have k:=uAQB z (uBQB c j)
  have h:locBi 0 0 (X^j:BiPoly L)=(locW+locT*locR)^j :=
   by simp[locBi,locC]
  rw[h];apply uD1H test;simpa only [one_mul,zero_add] using k
 .have zero:(p.coeff j).coeff i=0:=b i j (by omega)
  rw[zero];simp[locC,zero_mul,weighed,twCoeff]
lemma uAix (x y:L) {w W k:ℕ}(a:KerDIdx w W 1-> L)(f h:BiPoly L)(c:(∑ e,cC (a e)*ucS e.val)=(C f+C h*X:ContactPoly L))(d:OrdinaryOrder (shiftBi x y f) (2*k+1))(g:OrdinaryOrder (shiftBi x y h) (2*k+1)) :
  twOrdGE (∑ e,locC (a e)*udF x y e.val) (k+1):=by
 let A:=∑ e,locC (a e)*udF x y e.val
 have b:expand (L[X][X]) 2 A=locBi x y f+locBi x y h*locR:=by
  have e:=uCTc x y a;rw[c,map_add,map_mul] at e;simpa [A,locContact] using e
 have e:weighed (expand (L[X][X]) 2 A) (2*k+1):=by
  rw[b,uA3U x y f,uA3U x y h];apply uBQA (uA3T _ _ d);simpa using uAQB (uA3T _ _ g) (uAX5 (locR:LocalPoly L))
 intro i j small;have z:=e (2*i) j (by omega)
 unfold twCoeff at z ⊢;change ((expand (L[X][X]) 2 A).coeff (2*i)).coeff j=0 at z;rw[coeff_expand_mul' (by decide:0<2)] at z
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
local notation (priority := high) "X" => Polynomial.X
lemma uCaa (D:ubN)(i:I) :
  ((shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1).coeff 4).coeff 1 =
   ((shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0).coeff 5).coeff 0:=by
 rw[D.u22,D.uwD,Fin.sum_univ_three,Fin.sum_univ_three];simp only[Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow];norm_num
 have one (p:K[X]):(X*p).coeff 1=p.coeff 0:=by
  simpa only [Nat.zero_add] using (coeff_X_mul p 0)
 have a (p:K[X]):(p.comp (X^2)).coeff 1=0:=by
  rw[<-expand_eq_comp_X_pow,coeff_expand (by decide:0<2)]
  simp
 exact a _
lemma uCaw (D:ubN)(i:I)(a:D.k i=3)(d:((shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0).coeff 5).coeff 0≠0) :
  let f:=shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0;let h:=shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1
  OrdinaryOrder h 5/\¬OrdinaryOrder h 6/\OrdinaryOrder (corrected f h) 7:=by
 refine ⟨?_,?_,?_⟩
 .intro u v b
  exact (D.unm i).2 u v (by rw[a];exact b)
 .intro c
  exact d ((uCaa D i).symm.trans (c 1 4 (by decide)))
 .simpa only [a,show (2*3+1:ℕ)=7 by decide] using uAsT D i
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
local notation (priority := high) "X" => Polynomial.X
lemma urd {M:Type*} [Field M] [CharP M 2](p:BiPoly M)(x y:M) :
  residue (shiftBi x y p)=taylor y (p.map (evalRingHom x)):=by
 unfold residue shiftBi;rw[Polynomial.map_comp,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X,Polynomial.map_map]
 have a:(evalRingHom (0:M)).comp (compRingHom (C x+X))=evalRingHom x:=by
  apply RingHom.ext;intro q;change (q.comp (C x+X)).eval 0=q.eval x;simp[eval_comp]
 rw[a];simp[taylor_apply,add_comm]
lemma uDGD (D:ubN)(i:I)(c:D.F=(C D.f0+C D.f1*X:ContactPoly K))(a:¬twOrdGE
   (∑ e,locC (D.f_coord e)*udF (BinaryIRSProfile.domain i) (D.y i) e.val) (D.k i+1))(l:0< D.k i) :
  let f:=shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f0;let h:=shiftBi (BinaryIRSProfile.domain i) (D.y i) D.f1
  ∃ m,(m=2*D.k i-1\/m=2*D.k i)/\OrdinaryOrder f m/\OrdinaryOrder h m /\
   (¬OrdinaryOrder f (m+1)\/¬OrdinaryOrder h (m+1)):=by
 intro f h;have g:=D.unm i;have d:OrdinaryOrder f (2*D.k i-1):=g.1;have j:OrdinaryOrder h (2*D.k i-1):=g.2
 have b:(∑ e,cC (D.f_coord e)*ucS e.val)=
   (C D.f0+C D.f1*X:ContactPoly K):=by
  rw[<-c,ubN.F]
 by_cases v:OrdinaryOrder f (2*D.k i)/\OrdinaryOrder h (2*D.k i)
 .refine ⟨2*D.k i,Or.inr rfl,v.1,v.2,?_⟩
  by_contra! high
  exact a (uAix (BinaryIRSProfile.domain i) (D.y i)
   D.f_coord D.f0 D.f1 b high.1 high.2)
 .refine ⟨2*D.k i-1,Or.inl rfl,d,j,?_⟩
  have e:2*D.k i-1+1=2*D.k i:=by omega
  rwa [e,<-not_and_or]
