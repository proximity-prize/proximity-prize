import ProximityPrize.SubmissionBinaryLower.GroupOfP64C7Residual
import ProximityPrize.SubmissionBinaryLower.GroupOfP64Light
import ProximityPrize.SubmissionBinaryLower.GroupOfScalarSecant6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.uAY7
theorem M5O (a b c d:ℤ) (N:ℕ):
  6*∑ j∈Finset.range N,(a-b*j)*(c-d*j)=
   6*a*c*N-3*(a*d+b*c)*N*(N-1)+b*d*(N-1)*N*(2*N-1):=by
 induction N with
 | zero=>simp
 | succ N ih=>
   rw[Finset.sum_range_succ,mul_add,ih]
   push_cast
   ring
end ProximityPrize.SubmissionBinaryLower.uAY7
section
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uAY2
open uwY
theorem M5L (s q e:ℕ) (he:q*s<=e):
  6*((CG0 s q e).card:ℤ)=
   3*s*(s+1)*(e+1)-q*s*(s-1)*(s+1):=by
 rw[Rk9,Nat.cast_sum]
 have ht:∀ b∈Finset.range s,
   (((s-b)*(e+1-q*b):ℕ):ℤ)=
    ((s:ℤ)-1*b)*((e:ℤ)+1-q*b):=by
  intro b hb
  have hbs:b<=s:=Nat.le_of_lt (Finset.mem_range.mp hb)
  have hqb:q*b<=e+1:=(Nat.mul_le_mul_left q hbs).trans (by omega)
  rw[Nat.cast_mul,Nat.cast_sub hbs,Nat.cast_sub hqb]
  push_cast
  ring
 rw[Finset.sum_congr rfl ht,uAY7.M5O]
 ring
def u40 (s q d μ e:ℕ):ℤ:=
 6*μ*s*e+3*((d:ℤ)-q*μ)*s^2+
  6*μ*s+3*d*s+3*d*μ^2+3*q*s*μ^2
theorem Mre (s q d μ e:ℕ) (hμ:μ<=s) (he:q*s+d<=e):
  6*((CG0 s q e).card:ℤ) -
   6*((CG0 (s-μ) q (e-d)).card:ℤ)<=u40 s q d μ e:=by
 have hd:d<=e:=by omega
 have he':q*(s-μ)<=e-d:=by
  have hmul:=Nat.mul_le_mul_left q (Nat.sub_le s μ)
  omega
 rw[M5L s q e (by omega),M5L (s-μ) q (e-d) he']
 rw[Nat.cast_sub hμ,Nat.cast_sub hd]
 have hm:(0:ℤ)<=(μ:ℤ)*(μ-1):=by
  cases μ with
  | zero=>norm_num
  | succ μ=>
    rw[Nat.cast_succ,add_sub_cancel_right]
    positivity
 have hp:(0:ℤ)<=(μ:ℤ)*(μ-1)*(3*(e+1)+q*(μ+1)):=
  mul_nonneg hm (by positivity)
 have hn:(0:ℤ)<=6*(d:ℤ)*s*μ+3*d*μ+
   (μ:ℤ)*(μ-1)*(3*(e+1)+q*(μ+1)):=by positivity
 apply le_of_sub_nonneg
 convert hn using 1<;>unfold u40<;>ring
end uAY2
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uAoH
open Polynomial ufW ucV ukO uwY ut7
 u9i uAY2
variable {F ι:Type*} [Field F] [Fintype ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
theorem Jlu (R:Tri) (hR:R≠0) (D W q e h d:ℕ)
  (hRw:At9 0 q 1 d R) (hde:d<=e)
  (x:ι->F) (y:ι->F[X]) (hy:∀ i,(y i).natDegree<=q) (s:ι->ℕ)
  (Csz:(∑ i,(CG0 (s i) q e).card)<(Buc D W q e h).card+
   ∑ i,(CG0 (s i-YJ R (x i) (y i)) q (e-d)).card):
  ∃ (H:Tri) (G:ι->Tri),H≠0/\
   ucT.Weighted.Vi H D<=W/\H.natDegree<h/\
   At9 0 q 1 e H/\∀ i,Asn (H+R*G i) (x i) (y i) (s i):=by
 classical
 let C:ι->Finset (ℕ × ℕ × ℕ):=fun i=>
  CG0 (s i-YJ R (x i) (y i)) q (e-d)
 let T:ι->Finset (ℕ × ℕ × ℕ):=fun i=>CG0 (s i) q e
 have BQq:∀ i,At9 0 q 1 d (AaO R (x i) (y i)):=
  fun i=>uw4 R (x i) (y i) q d hRw (hy i)
 have DQY:∀ i (c:C i->F),
   DFe (T i) (AaO R (x i) (y i)*B5O (C i) c)=0→c=0:=by
  intro i c hc
  apply RpV (AaO R (x i) (y i))
   ((u4k R (x i) (y i)).not.mpr hR) (s i) q d (e-d)
   (BQq i) (C i) (T i) ?_ ?_ ?_ c hc
  .rintro ⟨a,b,l⟩ hp
   exact ((G3D _ q (e-d) a b l).mp hp).1
  .rintro ⟨a,b,l⟩ hp
   exact ((G3D _ q (e-d) a b l).mp hp).2
  .intro a b l hab hbl
   apply (G3D (s i) q e a b l).mpr
   exact ⟨hab,by simpa [Nat.add_sub_of_le hde] using hbl⟩
 obtain ⟨c,g,hc,hg⟩:=SCO R (Buc D W q e h) C T x y Csz DQY
 let H:=B5O (Buc D W q e h) c
 let BSN:ι->Tri:=fun i=>B5O (C i) (g i)
 let G:ι->Tri:=fun i=>CCr (-(Polynomial.C (x i))) (-(y i)) (BSN i)
 have hH:H≠0:=by
  intro hz
  apply hc
  apply Jj8 (Buc D W q e h)
  simpa [H] using hz
 have K2:=JjA D W q e h hH (u6f (Buc D W q e h) c)
 refine ⟨H,G,hH,K2.1,K2.2.1,K2.2.2,?_⟩
 intro i
 have K5:At9 0 q 1 (e-d) (BSN i):=by
  apply Jsf (u6f (C i) (g i))
  rintro ⟨a,b,l⟩ hp
  simpa using ((G3D _ q (e-d) a b l).mp hp).2
 have hpw:At9 0 q 1 e (AaO R (x i) (y i)*BSN i):=by
  simpa [Nat.add_sub_of_le hde] using (BQq i).mul K5
 have hh:=STu (AaO H (x i) (y i)+AaO R (x i) (y i)*BSN i)
  (s i) q e (OgU (uw4 H (x i) (y i) q e K2.2.2 (hy i)) hpw) (hg i)
 have K4:AaO (G i) (x i) (y i)=BSN i:=
  Jri (Polynomial.C (x i)) (y i) (BSN i)
 have heq:AaO (H+R*G i) (x i) (y i)=
   AaO H (x i) (y i)+AaO R (x i) (y i)*BSN i:=by
  rw[show AaO (H+R*G i) (x i) (y i)=
   AaO H (x i) (y i)+AaO (R*G i) (x i) (y i) from
   (CCr (Polynomial.C (x i)) (y i)).map_add H (R*G i)]
  rw[Mpz,K4]
 intro a b hab
 rw[heq]
 exact hh a b hab
end uAoH
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace upF
open Polynomial ufW ucV ukO uAY3 uwY
 ut7 uAoH BCHKSSubstitutionVanish
variable {F ι:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => ucT.Weighted.Vi
lemma uwg (R:Tri) (q e:ℕ) (hR:At9 0 q 1 e R) (j a:ℕ):
  ((R.coeff j).coeff a).natDegree<=e:=by
 apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
 intro l hl
 by_contra hn
 have h:=hR a j l hn
 omega
theorem M1g (R:Tri) (P:F[X]) (z:F) (D w:ℕ)
  (hR:wd R D<=w) (hP:P.natDegree<=D) (hs:Bas R P z≠0)
  (ω:ι ↪ F) (y:ι->F[X]) (A:Finset ι) (μ:ι->ℕ)
  (AdN:∀ i∈A,Asn R (ω i) (y i) (μ i))
  (AV1:∀ i∈A,P.eval (ω i)=(y i).eval z):
  0<=(w:ℤ)-D -∑ i∈A,((μ i-1:ℕ):ℤ):=by
 classical
 have AOH:=(Mwl R P z D w hR hP).resolve_left hs
 have AxE:∀ i∈A,μ i-1<=(Bas R P z).rootMultiplicity (ω i):=by
  intro i hi
  apply G2V (Polynomial.derivative R) (ω i) z (y i) P (μ i-1)
  .exact SUP R (ω i) (y i) (μ i) (AdN i hi)
  .exact AV1 i hi
  .exact hs
 have hn:∑ i∈A,(μ i-1)<=(Bas R P z).natDegree:=by
  calc
   _<=∑ i∈A,(Bas R P z).rootMultiplicity (ω i):=Finset.sum_le_sum AxE
   _<=_:=uiw.uzU _ ω A
 have hn':∑ i∈A,((μ i-1:ℕ):ℤ)<=(Bas R P z).natDegree:=by
  exact_mod_cast hn
 omega
variable [Fintype ι]
theorem JnL (R:Tri) (ADE:Irreducible R)
  (D w W q e d m:ℕ) (hRw:wd R D<=w) (BED:At9 0 q 1 d R) (hde:d<=e)
  (ω:ι ↪ F) (y:ι->F[X]) (hy:∀ i,(y i).natDegree<=q) (s:ι->ℕ)
  (Csz:(∑ i,(CG0 (s i) q e).card)<(Buc D W q e R.natDegree).card+
   ∑ i,(CG0 (s i-YJ R (ω i) (y i)) q (e-d)).card)
  (S:Finset F) (P:F->F[X]) (A:F->Finset ι) (r:F->ℕ)
  (hP:∀ z∈S,(P z).natDegree<=D)
  (Asl:∀ z∈S,triEval R z (P z)=0)
  (BIj:∀ z∈S,Bas R (P z) z≠0)
  (hr:∀ z∈S,r z<=m+1)
  (hμ:∀ z∈S,∀ i∈A z,1<=YJ R (ω i) (y i))
  (AV1:∀ z∈S,∀ i∈A z,(P z).eval (ω i)=(y i).eval z)
  (hb:∀ z∈S,∀ ρ<r z,
   2*(ρ:ℤ)*((w:ℤ)-D -∑ i∈A z,((YJ R (ω i) (y i)-1:ℕ):ℤ))<
    (∑ i∈A z,(s i:ℤ))-W):
  ∑ z∈S,r z<=(R.natDegree-1)*d+R.natDegree*e:=by
 obtain ⟨H,G,hH,hHw,DFg,hHyz,Dbo⟩:=
  Jlu R ADE.ne_zero D W q e R.natDegree d BED hde ω y hy s Csz
 have hc:=uAoK.Jr7 R H ADE hH DFg D w W d e m hRw hHw
  (uwg R q d BED) (uwg H q e hHyz)
  ω y (fun i=>YJ R (ω i) (y i)) s G S P A r hP Asl BIj hr hμ
  (fun _ _ i _=>G3T R (ω i) (y i))
  (fun _ _ i _=>Dbo i) AV1 hb
 exact hc.trans (Nat.add_le_add_right (Nat.mul_le_mul_right d (by omega)) _)
end upF
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower
namespace uAoR
open Polynomial ufW ucV ukO uAQ2 uAQ3
 upF uwY u9l uAY6 BCHKSSubstitutionVanish
variable {F ι:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => ucT.Weighted.Vi
theorem Jr7 (R H:Tri) (ADE:Irreducible R)
  (hH:H≠0) (BVC:H.natDegree<R.natDegree)
  (D w W d e m s:ℕ) (hRw:wd R D<=w) (hHw:wd H D<=W)
  (Etu:∀ j a,((R.coeff j).coeff a).natDegree<=d)
  (DFg:∀ j a,((H.coeff j).coeff a).natDegree<=e)
  (ω:ι ↪ F) (y:ι->F[X]) (μ:ι->ℕ) (i:ι)
  (Dbo:HT4 R H (ω i) (y i) s)
  (S:Finset F) (P:F->F[X]) (A:F->Finset ι) (r:F->ℕ)
  (hP:∀ z∈S,(P z).natDegree<=D)
  (Asl:∀ z∈S,triEval R z (P z)=0)
  (BIj:∀ z∈S,Bas R (P z) z≠0)
  (hr:∀ z∈S,r z<=m+1)
  (hμ:∀ z∈S,∀ j∈A z,1<=μ j)
  (IuC:∀ z∈S,∀ j∈A z,Asn R (ω j) (y j) (μ j))
  (AV1:∀ z∈S,∀ j∈A z,(P z).eval (ω j)=(y j).eval z)
  (Bfi:∀ z∈S,(P z).eval (ω i)≠(y i).eval z)
  (hb:∀ z∈S,∀ ρ<r z,
   2*(ρ:ℤ)*((w:ℤ)-D -∑ j∈A z,((μ j-1:ℕ):ℤ))<(s:ℤ)-W):
  ∑ z∈S,r z<=H.natDegree*d+R.natDegree*e:=by
 classical
 apply M57 R H ADE hH BVC d e Etu DFg S P r m Asl BIj hr
 intro z hz ρ hρ
 have HsD:ρ<=m:=by have:=hr z hz;omega
 have hi:i ∉ A z:=fun hi=>Bfi z hz (AV1 z hz i hi)
 let orders:ι->ℕ:=fun j=>if j=i then s else 2*ρ*(μ j-1)
 apply Mu6 R H (P z) z D w W m ρ hRw hHw (hP z hz)
  ω (insert i (A z)) orders
 .intro j hj
  rcases Finset.mem_insert.mp hj with he | hj
  .subst j
   simp only[orders,if_true]
   exact S2Z R H (ω i) z (P z) (y i) s m ρ Dbo (Bfi z hz)
    (Asl z hz) HsD
  .have hji:j≠i:=fun he=>hi (he ▸ hj)
   simp only[orders,if_neg hji]
   simpa only [zero_add] using M6Q R H (ω j) z (P z) (y j) (μ j) 0 m ρ
    (hμ z hz j hj) HsD (IuC z hz j hj) (fun a b hab=>by omega)
    (AV1 z hz j hj) (Asl z hz) (BIj z hz)
 .rw[Finset.sum_insert hi]
  have he:∑ j∈A z,(orders j:ℤ)=
    ∑ j∈A z,(2*(ρ:ℤ)*((μ j-1:ℕ):ℤ)):=by
   apply Finset.sum_congr rfl
   intro j hj
   have hji:j≠i:=fun he=>hi (he ▸ hj)
   simp[orders,hji]
  rw[he,<-Finset.mul_sum]
  simp only[orders,if_true]
  have hh:=hb z hz ρ hρ
  nlinarith
end uAoR
end ProximityPrize.SubmissionBinaryLower
section
namespace ProximityPrize.SubmissionBinaryLower
namespace urO
open uwY uAY2
theorem STQ (s q d μ e:ℕ) (he:q*s+d<=e):
  6*((CG0 s q e).card:ℤ) -
   6*((CG0 (s-μ) q (e-d)).card:ℤ)<=u40 s q d μ e:=by
 by_cases hμ:μ<=s
 .exact Mre s q d μ e hμ he
 have hsm:s<=μ:=by omega
 have hb:=Mre s q d s e le_rfl he
 have hzero:(CG0 (s-μ) q (e-d)).card=0:=by
  simp[CG0,box,Nat.sub_eq_zero_of_le hsm]
 have hz:(CG0 (s-s) q (e-d)).card=0:=by simp[CG0,box]
 rw[hzero,Nat.cast_zero,mul_zero,sub_zero]
 rw[hz,Nat.cast_zero,mul_zero,sub_zero] at hb
 apply hb.trans
 apply le_of_sub_nonneg
 have hp:(0:ℤ)<=((μ:ℤ)-s)*
   (6*s*e+3*d*(μ+s)+3*q*s*μ+6*s):=
  mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hsm)) (by positivity)
 convert hp using 1<;>unfold u40<;>ring
def BrX (q d E σ μ:ℕ):ℤ:=
 6*μ*σ*E+3*((d:ℤ)-q*μ)*σ^2
def IcE (q d σ μ:ℕ):ℕ:=
 6*μ*σ+3*d*σ+3*q*σ*μ^2
def Iam (d μ:ℕ):ℕ:=3*d*μ^2
theorem STP (T q d E σ μ:ℕ):
  u40 (T*σ) q d μ (T*E)=
   (T:ℤ)^2*BrX q d E σ μ+T*IcE q d σ μ+Iam d μ:=by
 unfold u40 BrX IcE Iam
 push_cast
 ring
theorem Mxs (A:ℤ) (L B C tP:ℕ) (hAL:A<L):
  ∃ T:ℕ,tP<=T/\0<T/\
   (T:ℤ)^2*A+T*B+C<(T:ℤ)^2*L:=by
 let T:=tP+B+C+1
 have hT:(0:ℤ)<T:=by dsimp[T];positivity
 have K8:(B:ℤ)+C<T:=by dsimp[T];push_cast;omega
 have hC:(C:ℤ)<=T*C:=by
  have I8Q:(1:ℤ)<=T:=by omega
  simpa using mul_le_mul_of_nonneg_right I8Q (Nat.cast_nonneg C)
 have K9:(T:ℤ)*B+C<T^2:=by
  have hm:=mul_lt_mul_of_pos_left K8 hT
  nlinarith
 have CjL:A+1<=(L:ℤ):=by omega
 refine ⟨T,by dsimp[T];omega,by dsimp[T];omega,?_⟩
 calc
  (T:ℤ)^2*A+T*B+C<T^2*A+T^2:=by linarith
  _=T^2*(A+1):=by ring
  _<=T^2*L:=mul_le_mul_of_nonneg_left CjL (sq_nonneg _)
theorem Jlv {ι:Type*} [Fintype ι]
  (D q d h U E tP:ℕ) (σ μ:ι->ℕ) (hU:0<U) (hE:0<E)
  (hσ:∀ i,q*σ i<E)
  (CjL:(∑ i,BrX q d E (σ i) (μ i))<6*(h:ℤ)*U*E):
  ∃ T:ℕ,tP<=T/\0<T/\d<=T*E/\
   (∑ i,(CG0 (T*σ i) q (T*E)).card)<
    (Buc D (T*U) q (T*E) h).card+
     ∑ i,(CG0 (T*σ i-μ i) q (T*E-d)).card:=by
 classical
 let A:ℤ:=∑ i,BrX q d E (σ i) (μ i)
 let L:ℕ:=6*h*U*E
 let B:ℕ:=∑ i,IcE q d (σ i) (μ i)
 let C:ℕ:=∑ i,Iam d (μ i)
 let K:ℕ:=6*h*h*(D*E+q*U)
 have hAL:A<(L:ℤ):=by simpa [A,L] using CjL
 obtain ⟨T,hT,FKA,DIe⟩:=Mxs A L (B+K) C
  (tP+h*D+q*h+d+1) hAL
 have hTU:h*D<=T*U:=by
  have hm:=Nat.mul_le_mul_left T (Nat.succ_le_of_lt hU)
  omega
 have hTE:q*h<=T*E:=by
  have hm:=Nat.mul_le_mul_left T (Nat.succ_le_of_lt hE)
  omega
 have hde:d<=T*E:=by
  have hm:=Nat.mul_le_mul_left T (Nat.succ_le_of_lt hE)
  omega
 have he:∀ i,q*(T*σ i)+d<=T*E:=by
  intro i
  calc
   q*(T*σ i)+d<=q*(T*σ i)+T:=Nat.add_le_add_left (by omega) _
   _=T*(q*σ i+1):=by ring
   _<=T*E:=Nat.mul_le_mul_left T (Nat.succ_le_of_lt (hσ i))
 have ACa:(∑ i,u40 (T*σ i) q d (μ i) (T*E))=
   (T:ℤ)^2*A+T*B+C:=by
  simp only[STP,Finset.sum_add_distrib,<-Finset.mul_sum,A,B,C,
   Nat.cast_sum]
 have Iug:6*(h:ℤ)*(T*U-h*D:ℕ)*(T*E-q*h:ℕ)=
   (T:ℤ)^2*L-T*K+6*q*(h:ℤ)^3*D:=by
  rw[Nat.cast_sub hTU,Nat.cast_sub hTE]
  dsimp[L,K]
  push_cast
  ring
 have Drr:(∑ i,u40 (T*σ i) q d (μ i) (T*E))<
   6*(h:ℤ)*(T*U-h*D:ℕ)*(T*E-q*h:ℕ):=by
  rw[ACa,Iug]
  have hp:(0:ℤ)<=6*q*(h:ℤ)^3*D:=by positivity
  push_cast at DIe
  nlinarith
 refine ⟨T,by omega,FKA,hde,?_⟩
 have hn:=Finset.sum_le_sum fun i (_:i∈(Finset.univ:Finset ι))=>
  STQ (T*σ i) q d (μ i) (T*E) (he i)
 simp only[Finset.sum_sub_distrib,<-Finset.mul_sum] at hn
 have hl:(h:ℤ)*(T*U-h*D:ℕ)*(T*E-q*h:ℕ)<=
   (Buc D (T*U) q (T*E) h).card:=by
  exact_mod_cast Mts D (T*U) q (T*E) h
 have hx:(∑ i,((CG0 (T*σ i) q (T*E)).card:ℤ))<
   (Buc D (T*U) q (T*E) h).card+
    ∑ i,((CG0 (T*σ i-μ i) q (T*E-d)).card:ℤ):=by
  linarith
 exact_mod_cast hx
end urO
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace umQ
open Polynomial ufW ucV ukO upF urO
 BCHKSSubstitutionVanish
lemma M4v (n b:ℤ) (C T a ρ:ℕ) (hn:0<=n) (hb:0<b)
  (hC:0<C) (hT:0<T) (ha:2*(a:ℤ)*n<=C*b) (hρ:ρ<T*a):
  2*(ρ:ℤ)*n<T*C*b:=by
 by_cases Sf:n=0
 .rw[Sf,mul_zero]
  positivity
 have hn':0<n:=by omega
 have K7:(ρ:ℤ)<T*a:=by exact_mod_cast hρ
 have hm:=mul_lt_mul_of_pos_right K7 (show 0<2*n by positivity)
 have hl:=mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg T)
 nlinarith
variable {F ι:Type*} [Field F] [Fintype ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => ucT.Weighted.Vi
noncomputable def Bau (R:Tri) (ω:ι ↪ F) (y:ι->F[X])
  (A:Finset ι) (w D:ℕ):ℤ:=
 (w:ℤ)-D -∑ i∈A,((YJ R (ω i) (y i)-1:ℕ):ℤ)
def DHY (σ:ι->ℕ) (A:Finset ι) (U:ℕ):ℤ:=(∑ i∈A,(σ i:ℤ))-U
theorem GBM (R:Tri) (ADE:Irreducible R)
  (D w q d U E C:ℕ) (hRw:wd R D<=w) (BED:At9 0 q 1 d R)
  (ω:ι ↪ F) (y:ι->F[X]) (hy:∀ i,(y i).natDegree<=q) (σ:ι->ℕ)
  (hU:0<U) (hE:0<E) (hC:0<C) (hσ:∀ i,q*σ i<E)
  (CjL:(∑ i,BrX q d E (σ i) (YJ R (ω i) (y i)))<
   6*(R.natDegree:ℤ)*U*E)
  (S:Finset F) (P:F->F[X]) (A:F->Finset ι) (a:F->ℕ)
  (hP:∀ z∈S,(P z).natDegree<=D)
  (Asl:∀ z∈S,triEval R z (P z)=0)
  (BIj:∀ z∈S,Bas R (P z) z≠0)
  (hμ:∀ z∈S,∀ i∈A z,1<=YJ R (ω i) (y i))
  (AV1:∀ z∈S,∀ i∈A z,(P z).eval (ω i)=(y i).eval z)
  (hb:∀ z∈S,0<DHY σ (A z) U)
  (D11:∀ z∈S,2*(a z:ℤ)*Bau R ω y (A z) w D<=
   C*DHY σ (A z) U):
  ∑ z∈S,a z<=R.natDegree*C*E:=by
 classical
 let μ:ι->ℕ:=fun i=>YJ R (ω i) (y i)
 have hqC:∀ i,q*(C*σ i)<C*E:=by
  intro i
  simpa [Nat.mul_left_comm] using Nat.mul_lt_mul_of_pos_left (hσ i) hC
 have IiY:(∑ i,BrX q d (C*E) (C*σ i) (μ i))<
   6*(R.natDegree:ℤ)*(C*U)*(C*E):=by
  have heq:∀ i,BrX q d (C*E) (C*σ i) (μ i)=
    (C:ℤ)^2*BrX q d E (σ i) (μ i):=by
   intro i
   unfold BrX
   push_cast
   ring
  rw[Finset.sum_congr rfl (fun i _=>heq i),<-Finset.mul_sum]
  have hh:=mul_lt_mul_of_pos_left CjL (show 0<(C:ℤ)^2 by positivity)
  convert hh using 1<;>push_cast<;>ring
 let B:=(R.natDegree-1)*d
 obtain ⟨T,hTB,hT,hde,Csz⟩:=Jlv D q d R.natDegree
  (C*U) (C*E) (B+1) (fun i=>C*σ i) μ
  (Nat.mul_pos hC hU) (Nat.mul_pos hC hE) hqC IiY
 let m:=T*∑ z∈S,a z
 have hN:∀ z∈S,0<=Bau R ω y (A z) w D:=by
  intro z hz
  exact M1g R (P z) z D w hRw (hP z hz) (BIj z hz) ω y (A z) μ
   (fun i _=>G3T R (ω i) (y i)) (AV1 z hz)
 have hc:=JnL R ADE D w (T*(C*U)) q (T*(C*E)) d m
  hRw BED hde ω y hy (fun i=>T*(C*σ i)) Csz S P A (fun z=>T*a z)
  hP Asl BIj (fun z hz=>?_) hμ AV1 (fun z hz ρ hρ=>?_)
 .rw[<-Finset.mul_sum] at hc
  change T*(∑ z∈S,a z)<=B+R.natDegree*(T*(C*E)) at hc
  rw[show R.natDegree*(T*(C*E))=T*(R.natDegree*C*E) by ring] at hc
  by_contra hn
  have A96:R.natDegree*C*E+1<=∑ z∈S,a z:=by omega
  have hmul:=Nat.mul_le_mul_left T A96
  rw[Nat.mul_add,Nat.mul_one] at hmul
  omega
 .have FGr:a z<=∑ z∈S,a z:=Finset.single_le_sum (fun _ _=>Nat.zero_le _) hz
  have hh:=Nat.mul_le_mul_left T FGr
  dsimp[m]
  omega
 .have heq:(∑ i∈A z,((T*(C*σ i):ℕ):ℤ))-(T*(C*U):ℕ)=
    (T:ℤ)*C*DHY σ (A z) U:=by
   unfold DHY
   simp only[Nat.cast_mul,<-Finset.mul_sum]
   ring
  rw[heq]
  exact M4v (Bau R ω y (A z) w D) (DHY σ (A z) U)
   C T (a z) ρ (hN z hz) (hb z hz) hC hT (D11 z hz) hρ
end umQ
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uAoO
open uwY
end uAoO
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uBSM
open Polynomial ufW ucV ukO upF umQ
 uAoO BCHKSSubstitutionVanish
variable {F ι:Type*} [Field F] [Fintype ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => ucT.Weighted.Vi
end uBSM
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uAoQ
open Polynomial ucV u9l
variable {F:Type*} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
theorem SCW (R:Tri) (ADE:Irreducible R) (hh:1<=R.natDegree)
  (x:F) (y:F[X]):
  ∃ (ν:ℕ) (R'':Polynomial (Polynomial F)),ν<=R.natDegree/\
   (AaO R x y).map (Polynomial.constantCoeff (R:=Polynomial F))=
    Polynomial.X^ν*R''/\R''.coeff 0≠0:=by
 let Q:=(AaO R x y).map (Polynomial.constantCoeff (R:=Polynomial F))
 have heq:Q=(yN R x).comp (Polynomial.X+Polynomial.C y):=by
  refine Polynomial.ext_iff.2 fun b=>?_
  simpa [Q,Polynomial.coeff_zero_eq_eval_zero] using G2a R x y b
 have hQ:Q≠0:=by
  rw[heq]
  exact comp_X_add_C_ne_zero_iff.mpr (Jlr ADE hh x)
 have hd:Polynomial.X^Q.natTrailingDegree∣Q:=
  Polynomial.X_pow_dvd_iff.mpr (fun _ hj=>Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hj)
 obtain ⟨R'',hR''⟩:=hd
 refine ⟨Q.natTrailingDegree,R'',?_,hR'',?_⟩
 .exact Q.natTrailingDegree_le_natDegree.trans
   (Polynomial.natDegree_map_le.trans (ICD R x y))
 .have hc:=Polynomial.coeff_natTrailingDegree_ne_zero.mpr hQ
  have he:=congrArg (fun G:Polynomial (Polynomial F)=>G.coeff Q.natTrailingDegree) hR''
  simp only[Polynomial.coeff_X_pow_mul',le_refl,if_true,Nat.sub_self] at he
  rwa [<-he]
end uAoQ
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace u9m
def EGC (h q d μ:ℕ):ℕ:=2*h*d/(h-μ)+2*q*h+1
lemma R9v (h q d μ:ℕ) (hμ:μ<h):
  2*h*d<(h-μ)*EGC h q d μ:=by
 have hh:=Nat.lt_mul_div_succ (2*h*d) (Nat.sub_pos_of_lt hμ)
 exact hh.trans_le (Nat.mul_le_mul_left _ (by unfold EGC;omega))
lemma RfX (h q d μ:ℕ):q*(2*h)<EGC h q d μ:=by
 calc
  q*(2*h)=2*q*h:=by ring
  _<=2*h*d/(h-μ)+2*q*h:=Nat.le_add_left _ _
  _<EGC h q d μ:=Nat.lt_succ_self _
theorem RfW (h q d μ:ℕ) (hh:0<h) (hμ:μ<h):
  urO.BrX q d (EGC h q d μ) (2*h) μ<
   6*(h:ℤ)*(h+μ)*EGC h q d μ:=by
 have he:2*(h:ℤ)*d<((h:ℤ)-μ)*EGC h q d μ:=by
  have hn:=R9v h q d μ hμ
  zify [hμ.le] at hn
  exact hn
 have hm:=mul_lt_mul_of_pos_left he (show 0<6*(h:ℤ) by positivity)
 unfold urO.BrX
 push_cast
 have hp:(0:ℤ)<=12*h^2*q*μ:=by positivity
 nlinarith
theorem R9w (h q d μ:ℕ) (hqh:q*h<=d) (hd:1<=d):
  (h-μ)*EGC h q d μ<=5*h*d:=by
 have he:=Nat.mul_div_le (2*h*d) (h-μ)
 have ht:h-μ<=h:=Nat.sub_le _ _
 have hm:=Nat.mul_le_mul ht hqh
 have hd':=Nat.mul_le_mul_left h hd
 unfold EGC
 nlinarith
end u9m
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uAoP
open Polynomial ufW ucV ukO umQ
 u9m BCHKSSubstitutionVanish
variable {F ι:Type*} [Field F] [Fintype ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => ucT.Weighted.Vi
theorem SP6 (R:Tri) (ADE:Irreducible R) (hh:1<=R.natDegree)
  (D w q d C:ℕ) (hd:1<=d) (hqh:q*R.natDegree<=d) (hC:0<C)
  (hRw:wd R D<=w) (BED:At9 0 q 1 d R)
  (ω:ι ↪ F) (y:ι->F[X]) (hy:∀ j,(y j).natDegree<=q) (i:ι)
  (S:Finset F) (P:F->F[X]) (A:F->Finset ι) (τ:F->ℕ)
  (hP:∀ z∈S,(P z).natDegree<=D)
  (Asl:∀ z∈S,triEval R z (P z)=0)
  (BIj:∀ z∈S,Bas R (P z) z≠0)
  (hμ:∀ z∈S,∀ j∈A z,1<=YJ R (ω j) (y j))
  (AV1:∀ z∈S,∀ j∈A z,(P z).eval (ω j)=(y j).eval z)
  (hi:∀ z∈S,i∈A z)
  (hτ:∀ z∈S,2*(τ z:ℤ)*Bau R ω y (A z) w D<=C):
  ∑ z∈S,τ z*(R.natDegree-YJ R (ω i) (y i))^2<=
   5*C*R.natDegree^2*d:=by
 classical
 let h:=R.natDegree
 let μ:=YJ R (ω i) (y i)
 change ∑ z∈S,τ z*(h-μ)^2<=5*C*h^2*d
 have B6m:μ<=h:=uy0 ADE hh (ω i) (y i)
 by_cases C7R:μ=h
 .simp[C7R]
 have Et6:μ<h:=by omega
 let σ:ι->ℕ:=fun j=>if j=i then 2*h else 0
 let U:=h+μ
 let E:=EGC h q d μ
 have hσ:∀ j,q*σ j<E:=by
  intro j
  by_cases hj:j=i
  .simpa [σ,hj] using RfX h q d μ
  .simp only[σ,if_neg hj,Nat.mul_zero]
   exact Nat.succ_pos _
 have CjL:(∑ j,urO.BrX q d E (σ j) (YJ R (ω j) (y j)))<
   6*(h:ℤ)*U*E:=by
  have he:(∑ j,urO.BrX q d E (σ j) (YJ R (ω j) (y j)))=
    urO.BrX q d E (2*h) μ:=by
   have ht:∀ j,urO.BrX q d E (σ j) (YJ R (ω j) (y j))=
     if j=i then urO.BrX q d E (2*h) μ else 0:=by
    intro j
    by_cases hj:j=i<;>simp[σ,hj,μ,urO.BrX]
   simp_rw[ht]
   simp
  rw[he]
  exact RfW h q d μ (by omega) Et6
 have hb:∀ z∈S,DHY σ (A z) U=(h-μ:ℕ):=by
  intro z hz
  have hs:∑ j∈A z,σ j=2*h:=by simp[σ,hi z hz]
  have hs':∑ j∈A z,(σ j:ℤ)=2*h:=by exact_mod_cast hs
  unfold DHY
  rw[hs',Nat.cast_sub B6m]
  dsimp[U]
  push_cast
  ring
 have hc:=umQ.GBM R ADE D w q d U E (C*(h-μ)) hRw BED
  ω y hy σ (by dsimp[U,h];omega) (by exact Nat.succ_pos _)
  (Nat.mul_pos hC (Nat.sub_pos_of_lt Et6)) hσ CjL S P A
  (fun z=>τ z*(h-μ)^2) hP Asl BIj hμ AV1 (fun z hz=>?_) (fun z hz=>?_)
 .have hn:=R9w h q d μ hqh hd
  apply hc.trans
  calc
   h*(C*(h-μ))*E=(C*h)*((h-μ)*E):=by ring
   _<=(C*h)*(5*h*d):=Nat.mul_le_mul_left _ hn
   _=_:=by ring
 .rw[hb z hz]
  exact_mod_cast Nat.sub_pos_of_lt Et6
 .rw[hb z hz]
  have ht:=mul_le_mul_of_nonneg_right (hτ z hz)
   (show 0<=((h-μ:ℕ):ℤ)^2 by positivity)
  push_cast
  nlinarith only[ht]
end uAoP
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uoM
open Polynomial ufW ucV ukO umQ
 uAoP BCHKSSubstitutionVanish
variable {F ι:Type*} [Field F] [Fintype ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => ucT.Weighted.Vi
noncomputable def mass (h:ℕ) (μ:ι->ℕ) (A:Finset ι):ℕ:=by
 classical
 exact ∑ i,if i∈A then (h-μ i)^2 else μ i^2
theorem RfV (R:Tri) (ADE:Irreducible R) (hh:1<=R.natDegree)
  (D w q d:ℕ) (hd:1<=d) (hqh:q*R.natDegree<=d)
  (hRw:wd R D<=w) (BED:At9 0 q 1 d R)
  (ω:ι ↪ F) (y:ι->F[X]) (hy:∀ j,(y j).natDegree<=q)
  (z:F) (P:F[X]) (A:Finset ι) (hP:P.natDegree<=D)
  (Asl:triEval R z P=0) (BIj:Bas R P z≠0)
  (hμ:∀ j∈A,1<=YJ R (ω j) (y j))
  (AV1:∀ j∈A,P.eval (ω j)=(y j).eval z)
  (i:ι) (hi:i∈A) (K3:YJ R (ω i) (y i)<R.natDegree):
  0<Bau R ω y A w D:=by
 classical
 by_contra hn
 have hn':Bau R ω y A w D<=0:=le_of_not_gt hn
 let M:=5*R.natDegree^2*d+1
 have hc:=SP6 R ADE hh D w q d 1 hd hqh (by norm_num) hRw BED ω y hy i
  ({z}:Finset F) (fun _=>P) (fun _=>A) (fun _=>M)
  (fun _ _=>hP) (fun v hv=>by simpa [Finset.mem_singleton.mp hv] using Asl)
  (fun v hv=>by simpa [Finset.mem_singleton.mp hv] using BIj) (fun _ _=>hμ)
  (fun v hv=>by simpa [Finset.mem_singleton.mp hv] using AV1)
  (fun _ _=>hi) (fun _ _=>?_)
 .simp only[Finset.sum_singleton,mul_one] at hc
  have ht:1<=(R.natDegree-YJ R (ω i) (y i))^2:=by
   have hs:=Nat.sub_pos_of_lt K3
   nlinarith
  have hm:=Nat.mul_le_mul_left M ht
  dsimp[M] at hc hm
  nlinarith
 .have hm:=mul_nonpos_of_nonneg_of_nonpos (show 0<=2*(M:ℤ) by positivity) hn'
  omega
end uoM
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace u6A
open uoM
variable {ι:Type*} [Fintype ι]
theorem MrU (h:ℕ) (μ:ι->ℕ) (A:Finset ι) (hμ:∀ i,μ i<=h):
  (mass h μ A:ℤ)=(h:ℤ)^2*A.card-2*h*(∑ i∈A,(μ i:ℤ))+
   ∑ i,(μ i:ℤ)^2:=by
 classical
 have ht:∀ i,((if i∈A then (h-μ i)^2 else μ i^2:ℕ):ℤ)=
   (if i∈A then (h:ℤ)^2-2*h*μ i else 0)+(μ i:ℤ)^2:=by
  intro i
  by_cases hi:i∈A
  .simp only[if_pos hi,Nat.cast_pow,Nat.cast_sub (hμ i)]
   ring
  .simp[hi]
 simp only[mass,Nat.cast_sum,ht,Finset.sum_add_distrib,Finset.sum_ite_mem,
  Finset.univ_inter,Finset.sum_const_zero,add_zero,Finset.sum_sub_distrib,
  Finset.sum_const,nsmul_eq_mul,<-Finset.mul_sum]
 ring
theorem IBF (μ:ι->ℕ) (A:Finset ι) (w D:ℕ)
  (hμ:∀ i∈A,1<=μ i):
  (w:ℤ)-D -∑ i∈A,((μ i-1:ℕ):ℤ)=
   (w:ℤ)-D-(∑ i∈A,(μ i:ℤ))+A.card:=by
 have he:(∑ i∈A,((μ i-1:ℕ):ℤ))=(∑ i∈A,(μ i:ℤ))-A.card:=by
  calc
   _=∑ i∈A,((μ i:ℤ)-1):=Finset.sum_congr rfl (fun i hi=>by
     simp[Nat.cast_sub (hμ i hi)])
   _=_:=by simp[Finset.sum_sub_distrib]
 rw[he]
 ring
end u6A
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uBSN
open Polynomial ufW ucV ukO umQ
 uoM BCHKSSubstitutionVanish
variable {F ι:Type*} [Field F] [Fintype ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => ucT.Weighted.Vi
end uBSN
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace u9k
open urO
def parameter (h q Q β:ℕ):ℕ:=8*h*Q/β+4*q*h+1
lemma SV1 (h q Q β:ℕ):0<parameter h q Q β:=by
 exact Nat.succ_pos _
lemma SV2 (h q Q β:ℕ):q*(4*h)<parameter h q Q β:=by
 calc
  q*(4*h)=4*q*h:=by ring
  _<=8*h*Q/β+4*q*h:=Nat.le_add_left _ _
  _<parameter h q Q β:=Nat.lt_succ_self _
lemma SV0 (h q Q β:ℕ) (hβ:0<β):8*h*Q<β*parameter h q Q β:=by
 have hm:=Nat.mod_lt (8*h*Q) hβ
 calc
  8*h*Q=β*(8*h*Q/β)+(8*h*Q) % β:=(Nat.div_add_mod _ _).symm
  _<β*(8*h*Q/β)+β:=Nat.add_lt_add_left hm _
  _=β*(8*h*Q/β+1):=by ring
  _<=β*parameter h q Q β:=Nat.mul_le_mul_left β (by unfold parameter;omega)
theorem SN3 {ι:Type*} [Fintype ι] (h q d Q β:ℕ) (μ:ι->ℕ)
  (hh:0<h) (hβ:0<β)
  (hQ:(Q:ℤ)=∑ i,((d:ℤ)-q*μ i)):
  (∑ i,BrX q d (parameter h q Q β) (4*h) (μ i))<
   6*(h:ℤ)*(4*(∑ i,μ i)+β)*parameter h q Q β:=by
 let E:=parameter h q Q β
 have heq:∀ i,BrX q d E (4*h) (μ i)=
   24*(h:ℤ)*E*μ i+48*(h:ℤ)^2*((d:ℤ)-q*μ i):=by
  intro i
  unfold BrX
  push_cast
  ring
 change (∑ i,BrX q d E (4*h) (μ i))<_
 rw[Finset.sum_congr rfl (fun i _=>heq i),Finset.sum_add_distrib,
  <-Finset.mul_sum,<-Finset.mul_sum,<-hQ]
 have hp:8*(h:ℤ)*Q<β*E:=by exact_mod_cast SV0 h q Q β hβ
 have hmul:=mul_lt_mul_of_pos_left hp (show 0<6*(h:ℤ) by positivity)
 push_cast
 nlinarith
end u9k
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uADT
open Polynomial ufW ucV ukO umQ u9k
 BCHKSSubstitutionVanish
variable {F ι:Type*} [Field F] [Fintype ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => ucT.Weighted.Vi
lemma JiA (R:Tri) (hR:R≠0) (q d:ℕ) (hw:At9 0 q 1 d R):
  q*R.natDegree<=d:=by
 have hb:R.coeff R.natDegree≠0:=by simpa using Polynomial.leadingCoeff_ne_zero.mpr hR
 obtain ⟨a,ha⟩:=Polynomial.nonempty_support_iff.mpr hb
 obtain ⟨l,hl⟩:=Polynomial.nonempty_support_iff.mpr (Polynomial.mem_support_iff.mp ha)
 have h:=hw a R.natDegree l (Polynomial.mem_support_iff.mp hl)
 omega
end uADT
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower
namespace urq
open Polynomial ufW ucV unf ut7 upF
 BCHKSSubstitutionVanish
variable {F ι:Type} [Field F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
lemma SOK (R:Tri) (x:F) (y:F[X]) (q d:ℕ)
  (hR:At9 0 q 1 d R) (hy:y.natDegree<=q):(Dm6 R x y).natDegree<=d:=by
 rw[Mpb]
 exact uwg _ q d (uw4 R x y q d hR hy) 0 0
theorem MsU (R:Tri) (hR:R≠0) (q d n:ℕ) (hw:At9 0 q 1 d R)
  (hn:Fintype.card ι<=n) (ω:ι ↪ F) (y:ι->F[X]) (hy:∀ i,(y i).natDegree<=q)
  (S:Finset F) (P:F->F[X]) (A:F->Finset ι)
  (Asl:∀ z∈S,triEval R z (P z)=0)
  (AV1:∀ z∈S,∀ i∈A z,(P z).eval (ω i)=(y i).eval z):
  (S.filter fun z=>¬ A z ⊆ lam ω y R).card<=n*d:=by
 classical
 have ACa:=S0d ω y R hR d
  (fun i=>SOK R (ω i) (y i) q d hw (hy i)) S P A Asl AV1
 have AeP:(S.filter fun z=>¬ A z ⊆ lam ω y R).card<=
   ∑ z∈S,(A z \ lam ω y R).card:=by
  rw[Finset.card_filter]
  apply Finset.sum_le_sum
  intro z _
  by_cases hz:A z ⊆ lam ω y R
  .simp[hz]
  .have UA:(A z \ lam ω y R).Nonempty:=Finset.sdiff_nonempty.mpr hz
   simpa [hz] using (Finset.card_pos.mpr UA:0<(A z \ lam ω y R).card)
 have K6:(Finset.univ \ lam ω y R).card<=n:=(Finset.card_le_univ _).trans hn
 exact AeP.trans (ACa.trans (Nat.mul_le_mul_right d K6))
end urq
namespace uAoI
variable {ι:Type*} [Fintype ι]
end uAoI
namespace urp
open Polynomial ufW ukO upF uoN
 BCHKSSubstitutionVanish
variable {F:Type} [Field F]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
lemma RtZ (R:Tri) (q d:ℕ) (hR:At9 0 q 1 d R):
  At9 0 q 1 d (Polynomial.derivative R):=by
 intro a b l hn
 have he:c3 (Polynomial.derivative R) a b l=c3 R a (b+1) l*((b:F)+1):=by
  unfold c3
  rw[Polynomial.coeff_derivative]
  rw[show ((b:Polynomial (Polynomial F))+1)=
   Polynomial.C (Polynomial.C ((b:F)+1)) by simp]
  rw[Polynomial.coeff_mul_C,Polynomial.coeff_mul_C]
 rw[he] at hn
 have h:=hR a (b+1) l (left_ne_zero_of_mul hn)
 nlinarith
lemma RtV (R:Tri) (w:ℕ) (hR:∀ j,(R.coeff j).natDegree<=w) (j:ℕ):
  ((Polynomial.derivative R).coeff j).natDegree<=w:=by
 rw[Polynomial.coeff_derivative]
 calc
  (R.coeff (j+1)*((j:Polynomial (Polynomial F))+1)).natDegree<=
    (R.coeff (j+1)).natDegree+((j:Polynomial (Polynomial F))+1).natDegree:=
   Polynomial.natDegree_mul_le
  _<=w+0:=by
   apply Nat.add_le_add (hR (j+1))
   rw[show ((j:Polynomial (Polynomial F))+1)=
    Polynomial.C ((j:Polynomial F)+1) by simp]
   simp
  _=w:=by omega
variable [Fintype F] [DecidableEq F]
theorem MsS (R:Tri) (ADE:Irreducible R) (hh:0<R.natDegree)
  (DeU:Polynomial.derivative R≠0) (D w q d:ℕ)
  (hRw:ucT.Weighted.Vi R D<=w) (BED:At9 0 q 1 d R)
  (hF:2*R.natDegree*w<Fintype.card F)
  (S:Finset F) (P:F->F[X]) (Asl:∀ z∈S,triEval R z (P z)=0):
  (S.filter fun z=>Bas R (P z) z=0).card<=2*R.natDegree*d:=by
 have AOH:(Polynomial.derivative R).natDegree<R.natDegree:=
  Polynomial.natDegree_derivative_lt (by omega)
 have CDI:¬ R∣Polynomial.derivative R:=by
  intro hd
  have hle:=Polynomial.natDegree_le_of_dvd hd DeU
  omega
 have hX:∀ j,(R.coeff j).natDegree<=w:=
  fun j=>(u32 R D j).trans hRw
 have hc:=IAl R (Polynomial.derivative R) ADE hh CDI d d w
  (uwg R q d BED)
  (uwg _ q d (RtZ R q d BED))
  hX (RtV R w hX) ?_
  (S.filter fun z=>Bas R (P z) z=0) P (fun z hz=>?_)
 .calc
   _<=(Polynomial.derivative R).natDegree*d+R.natDegree*d:=hc
   _<=R.natDegree*d+R.natDegree*d:=
    Nat.add_le_add_right (Nat.mul_le_mul_right d (Nat.le_of_lt AOH)) _
   _=_:=by ring
 .calc
   ((Polynomial.derivative R).natDegree+R.natDegree)*w<=(2*R.natDegree)*w:=
    Nat.mul_le_mul_right w (by omega)
   _<_:=hF
 .obtain ⟨hz,hzero⟩:=Finset.mem_filter.mp hz
  exact ⟨Asl z hz,hzero⟩
end urp
namespace urs
open Polynomial ufW ucV unf ukO
 urq urp BCHKSSubstitutionVanish
variable {F ι:Type} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => ucT.Weighted.Vi
noncomputable def Dmk (R:Tri) (ω:ι ↪ F) (y:ι->F[X]):Finset ι:=
 Finset.univ.filter fun i=>YJ R (ω i) (y i)=R.natDegree
end urs
namespace uBSL
open Polynomial ufW ucV unf uiw ukO
 uAoI urq urp BCHKSSubstitutionVanish
variable {F ι:Type} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
end uBSL
end ProximityPrize.SubmissionBinaryLower
section
namespace ProximityPrize.SubmissionBinaryLower
namespace urr
open Polynomial ufW ucV uiw
section CoefficientMap
variable {A B:Type*} [CommRing A] [CommRing B]
lemma M6z (f:A→+*B) (hf:Function.Injective f)
  (R:Polynomial (Polynomial A)) (D:ℕ):
  ucT.Weighted.Vi (R.map (Polynomial.mapRingHom f)) D=
   ucT.Weighted.Vi R D:=by
 unfold ucT.Weighted.Vi
 rw[Polynomial.support_map_of_injective R (Polynomial.map_injective _ hf)]
 apply Finset.sup_congr rfl
 intro j _
 rw[Polynomial.coeff_map,Polynomial.coe_mapRingHom,
  Polynomial.natDegree_map_eq_of_injective hf]
lemma LK3 (f:A→+*B) (hf:Function.Injective f)
  (R:Polynomial (Polynomial A)) (hR:R≠0):
  A51 (R.map (Polynomial.mapRingHom f))=A51 R:=by
 have Clf:R.map (Polynomial.mapRingHom f)≠0:=
  (Polynomial.map_ne_zero_iff (Polynomial.map_injective _ hf)).mpr hR
 apply le_antisymm
 .apply (u7c hR).mpr
  intro a b hab
  have hz:=(u7c Clf).mp le_rfl a b hab
  simp only[Polynomial.coeff_map,Polynomial.coe_mapRingHom] at hz
  apply hf
  simpa using hz
 .apply (u7c Clf).mpr
  intro a b hab
  have hz:=(u7c hR).mp le_rfl a b hab
  simp only[Polynomial.coeff_map,Polynomial.coe_mapRingHom,hz,map_zero]
lemma LJI (f:A→+*B) (R:Polynomial (Polynomial A)) (x y:A):
  (Polynomial.Bivariate.shift R x y).map (Polynomial.mapRingHom f)=
   Polynomial.Bivariate.shift (R.map (Polynomial.mapRingHom f)) (f x) (f y):=by
 have hp:∀ p:Polynomial A,(p.comp (Polynomial.X+Polynomial.C x)).map f=
   (p.map f).comp (Polynomial.X+Polynomial.C (f x)):=by
  intro p
  rw[Polynomial.map_comp]
  simp
 induction R using Polynomial.induction_on' with
 | add R S hR hS=>
   simpa [Polynomial.Bivariate.shift] using congrArg₂ (·+·) hR hS
 | monomial j p=>
   simp[Polynomial.Bivariate.shift,Polynomial.monomial_comp,hp]
end CoefficientMap
section Frobenius
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
noncomputable def DmX:Tri→+*Tri:=
 Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.expand F 2).toRingHom)
theorem JqH (R:Tri):DmX (B1B R)=R^2:=by
 have hh:DmX.comp B1B=frobenius Tri 2:=by
  ext c<;>simp[DmX,B1B,frobenius_def]
 simpa [frobenius_def] using RingHom.congr_fun hh R
lemma SGU {R:Tri} (hR:R≠0):B1B R≠0:=by
 intro hz
 have h:=JqH R
 rw[hz,map_zero] at h
 exact pow_ne_zero 2 hR h.symm
theorem Msg (R:Tri) (hR:R≠0) (D:ℕ):
  ucT.Weighted.Vi (B1B R) D=
   2*ucT.Weighted.Vi R D:=by
 have hi:Function.Injective ((Polynomial.expand F 2).toRingHom:F[X]->F[X]):=
  Polynomial.expand_injective (by norm_num)
 rw[<-M6z (Polynomial.expand F 2).toRingHom hi (B1B R) D]
 change ucT.Weighted.Vi (DmX (B1B R)) D=_
 rw[JqH,Jsj R hR D 2]
theorem MsZ (R:Tri) (q d:ℕ)
  (hw:At9 0 q 1 d (B1B R)):At9 0 (2*q) 1 d R:=by
 intro a b l hn
 have hn':c3 (B1B R) (a*2) (b*2) l≠0:=by
  unfold c3
  rw[Roh,Polynomial.coeff_map]
  exact fun hz=>hn (by simpa [c3] using hz)
 have h:=hw (a*2) (b*2) l hn'
 nlinarith
theorem Jh9 (R:Tri) (hR:R≠0) (x:F) (y:F[X]):
  YJ (B1B R) x y=2*YJ R x (Polynomial.expand F 2 y):=by
 let f:F[X]→+*F[X]:=(Polynomial.expand F 2).toRingHom
 have hf:Function.Injective f:=Polynomial.expand_injective (by norm_num)
 have heq:(AaO (B1B R) x y).map (Polynomial.mapRingHom f)=
   AaO (R^2) x (Polynomial.expand F 2 y):=by
  change (Polynomial.Bivariate.shift (B1B R) (Polynomial.C x) y).map
   (Polynomial.mapRingHom f)=_
  rw[LJI]
  have hx:f (Polynomial.C x)=Polynomial.C x:=by simp[f]
  rw[hx]
  change AaO (DmX (B1B R)) x (Polynomial.expand F 2 y)=_
  rw[JqH]
 have ht:=LK3 f hf (AaO (B1B R) x y)
  ((u4k _ x y).not.mpr (SGU hR))
 rw[heq] at ht
 change YJ (R^2) x (Polynomial.expand F 2 y)=YJ (B1B R) x y at ht
 rw[G2Y hR] at ht
 exact ht.symm
end Frobenius
end urr
end ProximityPrize.SubmissionBinaryLower
end
section
namespace ProximityPrize.SubmissionBinaryLower
namespace uAQ1
open Polynomial ufW ucV ukO upF uADT
 urr
variable {F ι:Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] [PerfectRing F 2]
 [Fintype ι] [DecidableEq ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => ucT.Weighted.Vi
local notation "ev" => BCHKSSubstitutionVanish.triEval
lemma Msr (R:Tri) (hR:R≠0) (q d:ℕ) (hq:0<q)
  (hw:At9 0 q 1 d R):ucT.YZ.uiM R 1<=2*d:=by
 have hqh:=JiA R hR q d hw
 have hh:R.natDegree<=d:=by
  have hm:=Nat.mul_le_mul_right R.natDegree (Nat.succ_le_of_lt hq)
  nlinarith
 unfold ucT.YZ.uiM
 apply Finset.sup_le
 intro j hj
 have Kj:j<=R.natDegree:=Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hj)
 have Hef:Polynomial.Bivariate.degreeX (R.coeff j)<=d:=by
  unfold Polynomial.Bivariate.degreeX
  apply Finset.sup_le
  intro a _
  exact uwg R q d hw j a
 omega
end uAQ1
end ProximityPrize.SubmissionBinaryLower
end
namespace ProximityPrize.SubmissionBinaryLower
namespace uAoL
open Polynomial ufW ucV ukO urr urs
variable {F ι:Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] [PerfectRing F 2]
 [Fintype ι] [DecidableEq ι]
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
local notation "wd" => ucT.Weighted.Vi
local notation "ev" => BCHKSSubstitutionVanish.triEval
lemma RWM (R:Tri) (hR:R≠0) (ω:ι ↪ F) (y:ι->F[X]):
  Dmk (B1B R) ω y=Dmk R ω (fun i=>Polynomial.expand F 2 (y i)):=by
 ext i
 simp only[Dmk,Finset.mem_filter,Finset.mem_univ,true_and,
  H9X,Jh9 R hR]
 omega
