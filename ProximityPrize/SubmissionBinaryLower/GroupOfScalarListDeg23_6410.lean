import ProximityPrize.SubmissionBinaryLower.PayBypass69
import ProximityPrize.SubmissionBinaryLower.ScalarTickets65
import ProximityPrize.SubmissionBinaryLower.QuadraticCase6410
set_option Elab.async false
section ReplayNew76
namespace ProximityPrize.SubmissionBinaryLower.uje
open ubl
open ubi uke
open ukM (A mult Bc1)
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 1024
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open ubt unw ueS uck ucK
open ukq (A1d)
open up4 (Model)
open ukM (A mult Bc1)
open ubx (ufs)
open BCHKSSubstitutionVanish
open scoped BigOperators
set_option maxHeartbeats 1700000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

namespace win76
private theorem FJ3 (k T H:ℕ) (ht:H≤T) (hh:H≤197):
  AWo (mult 16 7 12 k) 19 1 T-AWo (mult 16 7 12 k-k) 17 1 (T-H)≤
   (Dnq k:ℤ)*(T+1)+(Qc 93 17:ℤ)*((197+19+2*93:ℕ):ℤ):=by
 let μ:=mult 16 7 12 k
 let a:=Qc (μ-k) 17
 have EJk:μ≤93:=Bc1 16 7 12 k (by decide)
 have hA:a≤Qc 93 17:=
  u04 17 ((Nat.sub_le μ k).trans EJk)
 have L:=FlD (μ-k) 17
 have LL:Sv (μ-k) 17+a*H≤Qc 93 17*(197+19+2*93):=by
  have ACX:17+2*(μ-k)+H≤197+19+2*93:=by omega
  have AM1:=Nat.mul_le_mul hA ACX
  rw[Nat.mul_add] at AM1
  exact (Nat.add_le_add_right L _).trans AM1
 have rf:(Dnq k:ℤ)=(Qc μ 19:ℤ)-a:=by
  rw[LIQ]
  exact Nat.cast_sub ((u04 17 (Nat.sub_le μ k)).trans (FW2 μ (by decide)))
 have LC:(Sv (μ-k) 17:ℤ)+a*H≤(Qc 93 17:ℤ)*((197+19+2*93:ℕ):ℤ):=by
  exact_mod_cast LL
 have nn:(0:ℤ)≤Sv μ 19:=Int.natCast_nonneg _
 change AWo μ 19 1 T-AWo (μ-k) 17 1 (T-H)≤_
 unfold AWo
 rw[rf,Nat.cast_sub ht]
 dsimp only[a] at LC ⊢
 simp only[Nat.cast_one,one_mul]
 nlinarith only[LC,nn]

theorem OfV {Kc Kl:I→K} (f:Model Kc Kl) (AAq:UT 1 f.F≤197)
  (lo:(513:ℚ)/100≤(f.WF:ℚ)/wY) (hi:(f.WF:ℚ)/wY≤526/100):
  ∃ R:Nd (Polynomial K),R≠0∧
   R.natDegree≤(2*233053622+19*(5515505-2*(wY-1)))/wY∧
   (∀ j a,((R.coeff j).coeff a).natDegree≤2*350000000+19*197)∧
   ∀ (z:K) (P:K[X]) (S:Finset I),P.natDegree≤wY→A≤S.card→
    (∀ i∈S,P.eval (BinaryIRSProfile.domain i)=Kc i+z*Kl i)→
    ABm (ZG f.F z) P=0→triEval (f.F.coeff 1) z P≠0→
    triEval R z P=0:=by
 have wf:f.WF≤5515505:=by norm_num[wY] at hi;exact_mod_cast (show (f.WF:ℚ)≤5515505 by linarith)
 have wl:5379190≤f.WF:=by norm_num[wY] at lo;change 5379189<f.WF;exact_mod_cast (show (5379189:ℚ)<f.WF by linarith)
 let H:=UT 1 f.F
 have ht:H≤350000000:=AAq.trans (by decide)
 have n:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have budget:
   (∑ i,(AWo (mult 16 7 12 (f.k i)) 19 1 350000000 -
    AWo (mult 16 7 12 (f.k i)-f.k i) 17 1 (350000000-H)))<
   ArJ wY 233053622 19 1 350000000-ArJ wY (233053622-f.WF) 17 1 (350000000-H):=by
  have AwS:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>
   (FJ3 (f.k i) 350000000 H ht AAq).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (Fm7 (f.k i))) (by positivity)) _))
  simp only[Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul] at AwS
  apply lt_of_le_of_lt AwS
  have v:udw wY (233053622-f.WF) 17≤udw wY (233053622-5379190) 17:=
   u9M.E1w wY 17 (by decide) (Nat.sub_le_sub_left wl _)
  have cm:(0:ℤ)≤BK5 wY (233053622-f.WF) 17:=by positivity
  have cf:((udw wY (233053622-f.WF) 17:ℤ)*((350000000-H:ℕ)+1)≤
    (udw wY (233053622-5379190) 17:ℤ)*(350000000+1)):=by
   exact_mod_cast Nat.mul_le_mul v (Nat.add_le_add_right (Nat.sub_le 350000000 H) 1)
  have gm:(BK5 wY 233053622 19:ℤ)≤(udw wY 233053622 19:ℤ)*↑(233053622/(wY-1)):=by
   exact_mod_cast GBY _ _
  have cert:(N:ℤ)*(15230*((350000000:ℤ)+1)+(Qc 93 17:ℤ)*((197+19+2*93:ℕ):ℤ))<
    (udw wY 233053622 19:ℤ)*(350000000+1)-(udw wY 233053622 19:ℤ)*↑(233053622/(wY-1))-
    (udw wY (233053622-5379190) 17:ℤ)*(350000000+1):=by
   rw[ubt.Bjv,ubt.Bjv,ubt.EYN]
   decide+kernel
  unfold ArJ
  simp only[Nat.cast_one,one_mul,Nat.cast_ofNat]
  linarith only[cert,cm,cf,gm]
 exact ukM.IFD f 16 19 7 12 233053622 350000000 5515505
   (by decide) (by decide) wf (by decide) AAq ht
   (by apply le_trans _ (Nat.succ_le_succ (Nat.sub_le_sub_left AAq _));decide)
   (by omega) budget (by decide)
end win76
end ProximityPrize.SubmissionBinaryLower.uje
end ReplayNew76

set_option linter.all false
section
section
/-! The scalar specialization of the Large Iae. The height bound
and ACC-SP proof are adapted from `ScalarListHelpers6410`. -/
namespace ProximityPrize.SubmissionBinaryLower.usg
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ ucK
open udD (VJ AtI umT)
open ubx (A udz)
open uu6 (AGy)
open ueK (yY uqz leading B4r usK ura)
open scoped Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
private theorem uq6 {u:I→K} {AFP:Wa K}
  (f:Model u (fun _=>0) 1) (lift:f.F=AtI AFP):
  UT 1 f.F≤5:=by
 have zero:wYZ 0 f.F=0:=by rw[lift];exact uu5.u36 AFP
 have coeff:∀ k j i,(((f.F.coeff k).coeff j).coeff i).natDegree≤0:=
  unG zero.le
 rw[ujW]
 intro k j i UA
 have hkj:f.F.coeff k≠0:=fun h0=>UA (by simp[h0])
 have hk:k≤1:=(Polynomial.le_natDegree_of_ne_zero hkj).trans f.slope.le
 have hja:(f.F.coeff k).coeff j≠0:=fun h0=>UA (by simp[h0])
 have hj:j≤5:=(Polynomial.le_natDegree_of_ne_zero hja).trans (f.degree k)
 have DQS:=coeff k j i
 have h4:k=1→j≤4:=by
  intro hk1;subst hk1
  exact (Polynomial.le_natDegree_of_ne_zero hja).trans f.Uu.le
 rcases (show k=0∨k=1 by omega) with rfl | rfl
 ·omega
 ·have:=h4 rfl;omega
private theorem u2v {u:I→K} {AFP:Wa K} (f:Model u (fun _=>0) 1)
  (lift:f.F=AtI AFP) (i:I) (h3:f.k i=3)
  (P:K[X]) (root:ABm AFP P=0):P.eval (BinaryIRSProfile.domain i)=u i:=by
 have hex:yY f i:=uqz f i h3
 have UA:leading f i≠0:=B4r f i hex
 have AOH:(leading f i).natDegree≤106*1:=
  usK f ((uq6 f lift).trans (by decide)) i
 have hlt:(leading f i).roots.toFinset.card<Fintype.card K:=by
  rw[BF64.card_ext3]
  exact ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans AOH)).trans_lt (by norm_num)
 obtain ⟨z,hz⟩:∃ z:K,z ∉ (leading f i).roots.toFinset:=by
  by_contra A3f;push Not at A3f
  have:=Finset.card_le_card (show (Finset.univ:Finset K) ⊆ (leading f i).roots.toFinset from fun x _=>A3f x)
  rw[Finset.card_univ] at this;omega
 have EZu:(leading f i).eval z≠0:=fun h0=>
  hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots UA).mpr h0))
 have Amv:ABm (ZG f.F z) P=0:=by rw[lift,umT];exact root
 simpa using ura f i h3 z EZu P Amv
theorem uzN {u:I→K} {AFP:Wa K}
  (f:Model u (fun _=>0) 1) (lift:f.F=AtI AFP)
  (lo:5242874≤f.WF) (hi:f.WF<5872020)
  (charge:uc1.charge f<289413) (S:Finset (K[X]))
  (deg:∀ P∈S,P.natDegree≤wY)
  (many:∀ P∈S,A≤(AGy u P).card)
  (roots:∀ P∈S,ABm AFP P=0)
  (hl:5242874≤f.WF) (hu:f.WF<5872020)
  (Ask:541200+0*ACq f.k 3≤
   f.WF-5242874+4*ACq f.k 0+2*ACq f.k 1)
  (O1:∀ P∈S,((46016-((min 8300 (3*((f.WF-5242874+4*ACq f.k 0+2*ACq f.k 1)-541200)/10):ℕ):ℤ)-(ACq f.k 3:ℤ)/204)-(ACq f.k 3:ℤ)/3)≤VJ f.WF f.k (AGy u P)+(((AGy u P).card-1476660:ℕ):ℤ)):
  S.card≤5519:=by
 by_cases nonempty:S.Nonempty
 ·obtain ⟨lN,CMe⟩:=nonempty
  have ACC (P:K[X]) (hP:P∈S) (i:I) (h:f.k i=3):i∈AGy u P:=
   Finset.mem_filter.mpr ⟨Finset.mem_univ _,u2v f lift i h P (roots P hP)⟩
  have I6n:ACq f.k 3≤96471:=by
   change (uc1.BO0 f).card+3*ACq f.k 3<289413 at charge
   omega
  obtain ⟨Q,cert⟩:=Bx1 (Or.inl rfl) f lo hi hl hu
   ((uq6 f lift).trans (by decide)) I6n Ask
  have Adi (z:K) (_:z ∉ (∅:Finset K)) (P:K[X]) (hP:P∈S):
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
   have onF:ABm (ZG f.F z) P=0:=by
    rw[lift,umT]
    exact roots P hP
   exact cert.roots z P (AGy u P) (deg P hP) onF
    (fun i=>by rw[udz];simp[AGy]) (many P hP) (ACC P hP) (O1 P hP)
  have vK:(∅:Finset K).card+2402375*1<Fintype.card K:=by
   rw[BF64.card_ext3]
   norm_num
  exact (uzo.count Q cert.nonzero _ cert.AAq ∅ vK S Adi).trans (cert.degree.trans (by decide))
 ·rw[Finset.not_nonempty_iff_eq_empty.mp nonempty,Finset.card_empty]
  exact Nat.zero_le _
end ProximityPrize.SubmissionBinaryLower.usg
end
namespace ProximityPrize.SubmissionBinaryLower.uACx
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq ucZ ucK
open ubx (A Tg udz uhQ)
open udD (VJ AtI umT)
open uu6 (AGy)
open ucb
open BCHKSSubstitutionVanish
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
theorem MtU {deg height:ℕ} (AOH:1≤deg):
  ((1048576*deg:ℕ):ℚ)≤uhQ 1 deg height:=by
 unfold uhQ
 have h1:(0:ℚ)≤2*(deg:ℚ)-1:=by
  have:(1:ℚ)≤(deg:ℚ):=by exact_mod_cast AOH
  linarith
 have h2:(0:ℚ)≤(height:ℚ):=by positivity
 have h3:(0:ℚ)≤((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ):=by positivity
 have h4:(0:ℚ)≤1+(2*(wY:ℚ)-1)*(2*(deg:ℚ)-1)+2*((deg-(2*wY+1):ℕ):ℚ):=by
  have hw:(0:ℚ)≤2*(wY:ℚ)-1:=by norm_num[wY]
  have FRw:(0:ℚ)≤2*((deg-(2*wY+1):ℕ):ℚ):=by positivity
  nlinarith
 have LXW:(0:ℚ)≤(2*(deg:ℚ)-1)*(height:ℚ):=mul_nonneg h1 h2
 have LXX:(0:ℚ)≤(((N-wY:ℕ):ℚ)/((A-wY:ℕ):ℚ))*
   ((1:ℚ)*(deg:ℚ)+(height:ℚ)*
    (1+(2*(wY:ℚ)-1)*(2*(deg:ℚ)-1)+2*((deg-(2*wY+1):ℕ):ℚ))):=by
  apply mul_nonneg h3
  have hd0:(0:ℚ)≤(deg:ℚ):=by positivity
  nlinarith
 have DFk:((1048576*deg:ℕ):ℚ)=(1:ℚ)*((N-wY-1:ℕ):ℚ)*(deg:ℚ):=by
  have AeF:N-wY-1=1048576:=by decide
  rw[AeF];push_cast;ring
 linarith
private theorem QL {Kc Kl:I→K} {S:Finset K}
  {P:K→K[X]} {Az:K→Finset I} {budget:ℕ}
  (t:AaN Kc Kl 1 S P Az budget):
  ∃ (Q:Nd (Polynomial K)) (deg height:ℕ),
   Q≠0∧Q.natDegree≤deg∧(∀ j a,((Q.coeff j).coeff a).natDegree≤height)∧
   (∀ z∈S,triEval Q z (P z)=0)∧height≤budget∧1048576*deg≤budget:=by
 cases t with
 | BmN Q deg height nonzero AOH AYG Abb hpaid=>
  have hH:height≤budget:=by
   exact_mod_cast (le_max_left (height:ℚ) _).trans hpaid
  have hD:1048576*deg≤budget:=by
   rcases Nat.eq_zero_or_pos deg with rfl | AGG
   ·simp
   ·have h1:=MtU (height:=height) AGG
    exact_mod_cast (h1.trans ((le_max_right (height:ℚ) _).trans hpaid))
  exact ⟨Q,deg,height,nonzero,AOH,AYG,Abb,hH,hD⟩
 | lineOrder Q m deg height weight O1 wit chk nonzero AOH AYG _ Abb _=>
  by_cases DIg:wit.Inb=true
  ·simp only[uhe.A1e,DIg,ite_true,Bool.and_eq_true,decide_eq_true_eq] at chk
   have EZv:=chk.1
   have hle:=chk.2
   unfold udo.IAu at EZv
   simp only[Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at EZv
   have FHq:16*((A-wY)+O1)*N+N*10000^2≤wit.Cd*10000^2:=
    EZv.1.1.1.1.2
   clear EZv
   have N5:1048576≤wit.Cd:=by
    have h1:N*10000^2≤wit.Cd*10000^2:=le_trans (Nat.le_add_left _ _) FHq
    have h2:N≤wit.Cd:=Nat.le_of_mul_le_mul_right h1 (by decide:0<10000^2)
    exact (by decide:1048576≤N).trans h2
   have hH:height≤budget:=by
    have h1:1≤wit.Cd+max (4*weight/1048575) (4*deg)+deg+1:=Nat.le_add_left 1 _
    have h2:height≤(wit.Cd+max (4*weight/1048575) (4*deg)+deg+1)*height:=
     Nat.le_mul_of_pos_left height h1
    exact h2.trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hle))
   have hD:1048576*deg≤budget:=by
    have h1:1048576*deg≤(wit.Cd+max (4*weight/1048575) (4*deg)+deg)*1*deg:=by
     rw[mul_one]
     exact Nat.mul_le_mul_right deg (N5.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
    exact h1.trans ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans hle))
   exact ⟨Q,deg,height,nonzero,AOH,AYG,Abb,hH,hD⟩
  ·simp only[uhe.A1e,ite_eq_right DIg,decide_eq_true_eq] at chk
   rcases chk with ⟨CRu,HaD⟩
   set den:ℕ:=1476660-1048575
   have HUh:0<den:=by decide
   have hH:height≤budget:=by
    have h1:1≤2*deg-1:=by omega
    have h2:height*den≤((2*deg-1)*den+(2097152-1048575)*
      (1+(2*1048575-1)*(2*deg-1)+2*(deg-(2*1048575+1))))*height:=by
     rw[Nat.mul_comm height den]
     exact Nat.mul_le_mul_right height (Nat.le_trans (Nat.le_mul_of_pos_left den h1) (Nat.le_add_right _ _))
    exact Nat.le_of_mul_le_mul_right (h2.trans (by omega)) HUh
   have hD:1048576*deg≤budget:=by
    have AeF:1*(2097152-1048575-1)*deg*den=(1048576*deg)*den:=by ring
    have h1:(1048576*deg)*den≤budget*den:=by
     rw[← AeF];omega
    exact Nat.le_of_mul_le_mul_right h1 HUh
   exact ⟨Q,deg,height,nonzero,AOH,AYG,Abb,hH,hD⟩
private theorem Q3 {R:Type*} [CommRing R]
  (A:Polynomial (Polynomial R)) (B:Polynomial R) (H:ℕ)
  (hA:∀ a,(A.coeff a).natDegree≤H) (a:ℕ):
  ((A*B.map Polynomial.C).coeff a).natDegree≤H:=by
 rw[Polynomial.coeff_mul]
 refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun ab _=>?_)
 dsimp only[Function.comp_apply]
 rw[Polynomial.coeff_map]
 exact (Polynomial.natDegree_mul_le).trans (by rw[Polynomial.natDegree_C,add_zero];exact hA ab.1)
private theorem Q6
  (Q:Nd (Polynomial K)) (P:Polynomial K) (H:ℕ)
  (hH:∀ j a,((Q.coeff j).coeff a).natDegree≤H) (a:ℕ):
  ((Q.eval (P.map Polynomial.C)).coeff a).natDegree≤H:=by
 rw[Polynomial.eval_eq_sum,Polynomial.sum_def,finsetSum_coeff]
 refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _=>?_)
 dsimp only[Function.comp_apply]
 rw[← Polynomial.map_pow]
 exact Q3 (Q.coeff j) (P^j) H (hH j) a
private theorem MP
  (Q:Nd (Polynomial K)) (P:Polynomial K) (z:K):
  (Q.eval (P.map Polynomial.C)).map (Polynomial.evalRingHom z)=triEval Q z P:=by
 unfold triEval
 have h1:=Polynomial.eval_map_apply (p:=Q) (Polynomial.mapRingHom (Polynomial.evalRingHom z)) (P.map Polynomial.C)
 have h2:(Polynomial.mapRingHom (Polynomial.evalRingHom z)) (P.map Polynomial.C)=P:=by
  rw[Polynomial.coe_mapRingHom,Polynomial.map_map]
  have hid:(Polynomial.evalRingHom z).comp Polynomial.C=RingHom.id K:=by ext c;simp
  rw[hid,Polynomial.map_id]
 rw[h2] at h1
 exact h1.symm
private theorem Qn
  (Q:Nd (Polynomial K)) (P:Polynomial K) (H:ℕ)
  (hH:∀ j a,((Q.coeff j).coeff a).natDegree≤H)
  (Tz:Finset K) (L8:H<Tz.card)
  (Amv:∀ z∈Tz,triEval Q z P=0):
  ∀ z:K,triEval Q z P=0:=by
 have hzero:Q.eval (P.map Polynomial.C)=0:=by
  apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro a
  change (Q.eval (P.map Polynomial.C)).coeff a=0
  set c:Polynomial K:=(Q.eval (P.map Polynomial.C)).coeff a
  by_contra hc
  have NL:Tz ⊆ c.roots.toFinset:=by
   intro z hz
   rw[Multiset.mem_toFinset,Polynomial.mem_roots hc,Polynomial.IsRoot.def]
   have h1:=congrArg (fun p:Polynomial K=>p.coeff a) (MP Q P z)
   rw[Polynomial.coeff_map,Polynomial.coe_evalRingHom,Amv z hz,Polynomial.coeff_zero] at h1
   exact h1
  have hle:=(Finset.card_le_card NL).trans
   ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' c).trans
    (Q6 Q P H hH a)))
  omega
 intro z
 rw[← MP,hzero,Polynomial.map_zero]
theorem M4n
  (Q:Nd (Polynomial K)) (deg H:ℕ)
  (hQ:Q≠0) (AOH:Q.natDegree≤deg)
  (hH:∀ j a,((Q.coeff j).coeff a).natDegree≤H)
  (Dbr:H<Fintype.card K)
  (T:Finset (Polynomial K)):
  (T.filter fun P=>∃ Tz:Finset K,H<Tz.card∧∀ z∈Tz,triEval Q z P=0).card≤deg:=by
 classical
 let j:=Q.natDegree
 let a:=(Q.coeff j).natDegree
 let c:=(Q.coeff j).coeff a
 have hQj:Q.coeff j≠0:=by simpa only [j,Polynomial.coeff_natDegree] using Polynomial.leadingCoeff_ne_zero.mpr hQ
 have hc:c≠0:=by simpa only [c,a,Polynomial.coeff_natDegree] using Polynomial.leadingCoeff_ne_zero.mpr hQj
 have Ar4:c.roots.toFinset.card<(Finset.univ:Finset K).card:=by
  rw[Finset.card_univ]
  exact ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' c).trans (hH j a))).trans_lt Dbr
 obtain ⟨AF7,_,BIn⟩:=Finset.exists_mem_notMem_of_card_lt_card Ar4
 have hcz:c.eval AF7≠0:=fun h0=>
  BIn (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hc).mpr h0))
 let q:=BFx Q AF7
 have hq:q≠0:=by
  intro eq0
  have h1:=congrArg (fun g:Nd K=>(g.coeff j).coeff a) eq0
  apply hcz
  simpa only [q,BFx,Polynomial.coeff_map,Polynomial.coe_mapRingHom,
   Polynomial.coe_evalRingHom,Polynomial.coeff_zero,c] using h1
 let F:=T.filter fun P=>∃ Tz:Finset K,H<Tz.card∧∀ z∈Tz,triEval Q z P=0
 have AQ2:F ⊆ q.roots.toFinset:=by
  intro P hP
  rw[Multiset.mem_toFinset,Polynomial.mem_roots hq,Polynomial.IsRoot.def]
  obtain ⟨Tz,L8,Amv⟩:=(Finset.mem_filter.mp hP).2
  exact Qn Q P H hH Tz L8 Amv AF7
 calc
  F.card≤q.roots.toFinset.card:=Finset.card_le_card AQ2
  _≤q.roots.card:=Multiset.toFinset_card_le _
  _≤q.natDegree:=Polynomial.card_roots' _
  _≤Q.natDegree:=Polynomial.natDegree_map_le
  _≤deg:=AOH
theorem M4m
  {u:I→K} {budget:ℕ} (C6V:budget<Fintype.card K)
  (T:Finset (Polynomial K)) (U:Polynomial K→Finset K)
  (CjN:∀ P∈T,budget<(U P).card)
  (K2:K→Polynomial K) (hconst:∀ P∈T,∀ z∈U P,K2 z=P)
  (Az:K→Finset I)
  (KX:AFe u (fun _=>0) 1 (T.biUnion U) K2 Az budget):
  1048576*T.card≤budget:=by
 classical
 obtain ⟨E,n,parts,cost,_,cov,ALi,total⟩:=KX
 choose Q deg height hQ AOH hH Abb hHcost hDcost using fun i:Fin n=>
  QL (ALi i)
 have N4:T ⊆ Finset.univ.biUnion (fun i:Fin n=>
   T.filter fun P=>∃ Tz:Finset K,height i<Tz.card∧∀ z∈Tz,triEval (Q i) z P=0):=by
  intro P hP
  have hex:∃ i:Fin n,height i<(U P ∩ parts i).card:=by
   by_contra hno
   push Not at hno
   have PL:U P ⊆ (U P ∩ E) ∪ Finset.univ.biUnion (fun i:Fin n=>U P ∩ parts i):=by
    intro z hz
    have hzS:z∈T.biUnion U:=Finset.mem_biUnion.mpr ⟨P,hP,hz⟩
    rcases Finset.mem_union.mp (cov hzS) with hE | hparts
    ·exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz,hE⟩)
    ·obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp hparts
     exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_inter.mpr ⟨hz,hi⟩⟩)
   have N7:(U P).card≤budget:=by
    calc
     (U P).card
      ≤((U P ∩ E) ∪ Finset.univ.biUnion (fun i:Fin n=>U P ∩ parts i)).card:=
       Finset.card_le_card PL
     _≤(U P ∩ E).card+(Finset.univ.biUnion (fun i:Fin n=>U P ∩ parts i)).card:=
       Finset.card_union_le _ _
     _≤E.card+∑ i:Fin n,(U P ∩ parts i).card:=
       Nat.add_le_add (Finset.card_le_card Finset.inter_subset_right) Finset.card_biUnion_le
     _≤E.card+∑ i:Fin n,height i:=
       Nat.add_le_add_left (Finset.sum_le_sum fun i _=>hno i) _
     _≤E.card+∑ i:Fin n,cost i:=
       Nat.add_le_add_left (Finset.sum_le_sum fun i _=>hHcost i) _
     _≤budget:=total
   exact (not_le_of_gt (CjN P hP)) N7
  obtain ⟨i,hi⟩:=hex
  refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hP,U P ∩ parts i,hi,?_⟩⟩
  intro z hz
  rw[← hconst P hP z (Finset.mem_inter.mp hz).1]
  exact Abb i z (Finset.mem_inter.mp hz).2
 have LR:T.card≤∑ i:Fin n,deg i:=by
  calc
   T.card
    ≤(Finset.univ.biUnion (fun i:Fin n=>
      T.filter fun P=>∃ Tz:Finset K,height i<Tz.card∧∀ z∈Tz,triEval (Q i) z P=0)).card:=
     Finset.card_le_card N4
   _≤∑ i:Fin n,(T.filter fun P=>∃ Tz:Finset K,height i<Tz.card∧∀ z∈Tz,triEval (Q i) z P=0).card:=
     Finset.card_biUnion_le
   _≤∑ i:Fin n,deg i:=by
     apply Finset.sum_le_sum;intro i _
     have hHi:height i<Fintype.card K:=by
      have Qv:cost i≤budget:=by
       have h1:cost i≤∑ j:Fin n,cost j:=
        Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
       omega
      exact (hHcost i).trans_lt (Qv.trans_lt C6V)
     exact M4n (Q i) (deg i) (height i) (hQ i) (AOH i) (hH i) hHi T
 calc
  1048576*T.card
   ≤1048576*∑ i:Fin n,deg i:=Nat.mul_le_mul_left _ LR
  _=∑ i:Fin n,1048576*deg i:=Finset.mul_sum _ _ _
  _≤∑ i:Fin n,cost i:=Finset.sum_le_sum fun i _=>hDcost i
  _≤budget:=by omega
theorem SCM {α:Type*} [DecidableEq α] [Nonempty α]
  (T:Finset α) (M:ℕ) (Dbr:T.card*M≤Fintype.card K):
  ∃ (B:α→Finset K) (inv:K→α),
   (∀ x∈T,(B x).card=M)∧
   (∀ x∈T,∀ z∈B x,inv z=x):=by
 classical
 let eT:↥T ≃ Fin T.card:=Fintype.equivFinOfCardEq (Fintype.card_coe T)
 let eK:K ≃ Fin (Fintype.card K):=Fintype.equivFin K
 let idx (x:α):ℕ:=if h:x∈T then (eT ⟨x,h⟩).val else 0
 have hlt (x:α) (hx:x∈T) (j:Fin M):idx x*M+j.val<Fintype.card K:=by
  have hi:idx x<T.card:=by simp only[idx,dite_eq_left hx];exact (eT ⟨x,hx⟩).isLt
  have h1:idx x*M+j.val<(idx x+1)*M:=by
   rw[Nat.add_mul,one_mul];exact Nat.add_lt_add_left j.isLt _
  have h2:(idx x+1)*M≤T.card*M:=Nat.mul_le_mul_right M hi
  exact h1.trans_le (h2.trans Dbr)
 let B (x:α):Finset K:=
  if hx:x∈T then
   Finset.univ.image fun j:Fin M=>eK.symm ⟨idx x*M+j.val,hlt x hx j⟩
  else ∅
 have hBcard (x:α) (hx:x∈T):(B x).card=M:=by
  simp only[B,dite_eq_left hx]
  rw[Finset.card_image_of_injective]
  ·simp
  ·intro j1 j2 heq
   have h1:=eK.symm.injective heq
   have h2:idx x*M+j1.val=idx x*M+j2.val:=congrArg Fin.val h1
   exact Fin.ext (by omega)
 by_cases hTne:T.Nonempty
 ·obtain ⟨x0,_⟩:=hTne
  let inv (z:K):α:=
   if h:(eK z).val/M<T.card then (eT.symm ⟨(eK z).val/M,h⟩).val else x0
  refine ⟨B,inv,hBcard,?_⟩
  intro x hx z hz
  simp only[B,dite_eq_left hx,Finset.mem_image,Finset.mem_univ,true_and] at hz
  obtain ⟨j,rfl⟩:=hz
  have hdiv:(eK (eK.symm ⟨idx x*M+j.val,hlt x hx j⟩)).val/M=idx x:=by
   rw[eK.apply_symm_apply];dsimp only
   have hM:0<M:=Nat.pos_of_ne_zero (fun h0=>by rw[h0] at j;exact Fin.elim0 j)
   rw[Nat.mul_comm,Nat.mul_add_div hM,Nat.div_eq_of_lt j.isLt,add_zero]
  have hi:idx x<T.card:=by simp only[idx,dite_eq_left hx];exact (eT ⟨x,hx⟩).isLt
  simp only[inv,hdiv,dite_eq_left hi]
  have CEo:(⟨idx x,hi⟩:Fin T.card)=eT ⟨x,hx⟩:=by
   apply Fin.ext;simp only[idx,dite_eq_left hx]
  rw[CEo,eT.symm_apply_apply]
 ·have hem:T=∅:=Finset.not_nonempty_iff_eq_empty.mp hTne
  subst hem
  exact ⟨fun _=>∅,fun _=>Classical.arbitrary _,fun _ h=>(Finset.notMem_empty _ h).elim,
   fun _ h=>(Finset.notMem_empty _ h).elim⟩
theorem MuK (u:I→K)
  {d m s Mg AIs AGM Agy AYm:ℕ}
  (AM9:ukI.Cwu d m s AIs AGM Agy AYm 1=true)
  (hd1:1≤d) (hds:d≤s) (hm:0<m)
  (Bu3:0<AGM) (ARc:d*(wY-1)≤Mg)
  (ByD:(Mg:ℚ)/(wY:ℚ)≤(AIs:ℚ)/(AGM:ℚ))
  (WZ:UK wY Mg d→K)
  (ADE:Irreducible (AZy (∑ e:UK wY Mg d,cC (Polynomial.C (WZ e))*ucS e.1)))
  (Bhf:(∑ e:UK wY Mg d,cC (Polynomial.C (WZ e))*ucS e.1).natDegree=d)
  (ByB:AAE wY (∑ e:UK wY Mg d,cC (Polynomial.C (WZ e))*ucS e.1)=Mg)
  (k:I→ℕ)
  (Bxx:∀ i:I,
   let Fi:=∑ e:UK wY Mg d,YS (Polynomial.C (WZ e))*
    udF (C (BinaryIRSProfile.domain i)) (C (u i)) e.1
   AHM Fi (k i)∧(k i<m→∃ p q,p+q=k i∧AVm Fi p q≠0))
  (A5i:(0:ℚ)<ukI.BF0 d m s ((Mg:ℚ)/(wY:ℚ)) -
   (∑ i:I,udo.A1f d m s (k i))/(N:ℚ))
  (T:Finset (K[X]))
  (hT:∀ P∈T,P.natDegree≤wY∧A≤(AGy u P).card∧
   ABm (∑ e:UK wY Mg d,cC (WZ e)*ucS e.1) P=0):
  T.card≤1_500_000_000_000:=by
 classical
 let fc:UK wY Mg d→K[X]:=fun e=>Polynomial.C (WZ e)
 let XB:Wa (Polynomial K):=∑ e:UK wY Mg d,cC (fc e)*ucS e.1
 have Bp2:XB≠0:=fun h0=>ADE.ne_zero (by change AZy XB=0;rw[h0,map_zero])
 have CC3:wYZ 0 XB≤0:=by
  apply u9H (by decide:0<wY) fc
  intro e _;simp[fc]
 let W:ℕ:=2*A*m-1
 have hN:Fintype.card I=N:=BinaryIRSProfile.card_index
 have BMh:(0:ℚ)<(wY:ℚ):=by norm_num[wY]
 let Bj1:I→ℕ:=fun i=>min (k i) m
 have Cx1:∀ i,udo.A1f d m s (Bj1 i)=
   udo.A1f d m s (k i):=by
  intro i;unfold udo.A1f Bj1
  rw[show m-min (k i) m=m-k i by omega]
 have IdL:(0:ℚ)<ukI.BF0 d m s ((Mg:ℚ)/(wY:ℚ)) -
   (∑ i:I,udo.A1f d m s (Bj1 i))/(N:ℚ):=by
  simpa only [Cx1] using A5i
 have Ilq:=ukI.M6K d m s Mg hm
  (c:=(Mg:ℚ)/wY) (by rw[div_mul_cancel₀ _ BMh.ne'])
 have MM:(0:ℚ)<(N:ℚ)*(m:ℚ)*(m:ℚ):=by
  have:(0:ℚ)<(m:ℚ):=by exact_mod_cast hm
  have:(0:ℚ)<(N:ℚ):=by decide
  positivity
 have Mr:(∑ i:I,udo.A1f d m s (Bj1 i))/(N:ℚ)<
   ((udw wY W s-udw wY (W-Mg) (s-d):ℕ):ℚ)/((N:ℚ)*m*m):=
  lt_of_lt_of_le (by linarith only[IdL]) Ilq
 have Lx:(∑ i:I,((Qc m s-Qc (m-Bj1 i) (s-d):ℕ):ℚ))<
   ((udw wY W s-udw wY (W-Mg) (s-d):ℕ):ℚ):=by
  have hmul:=mul_lt_mul_of_pos_right Mr MM
  have h1:(∑ i:I,udo.A1f d m s (Bj1 i))/(N:ℚ)*((N:ℚ)*m*m)=
    ∑ i:I,((Qc m s-Qc (m-Bj1 i) (s-d):ℕ):ℚ):=by
   unfold udo.A1f
   have BZW:(m:ℚ)≠0:=by exact_mod_cast hm.ne'
   have Pq:(N:ℚ)≠0:=by decide
   have hm2:(m:ℚ)*(m:ℚ)≠0:=mul_ne_zero BZW BZW
   rw[div_mul_eq_mul_div,Finset.sum_mul]
   calc
    (∑ i:I,((Qc m s-Qc (m-Bj1 i) (s-d):ℕ):ℚ)/((m:ℚ)*m)*((N:ℚ)*m*m))/(N:ℚ)
     =(∑ i:I,((Qc m s-Qc (m-Bj1 i) (s-d):ℕ):ℚ)*(N:ℚ))/(N:ℚ):=
      congrArg (fun x:ℚ=>x/(N:ℚ)) (Finset.sum_congr rfl fun i _=>by
       rw[show (N:ℚ)*(m:ℚ)*(m:ℚ)=((m:ℚ)*(m:ℚ))*(N:ℚ) by ring,
        ← mul_assoc,div_mul_cancel₀ _ hm2])
    _=_:=by rw[← Finset.sum_mul,mul_div_cancel_right₀ _ Pq]
  rw[h1,div_mul_cancel₀ _ MM.ne'] at hmul
  exact hmul
 have Rt:(∑ i:I,(Qc m s-Qc (m-Bj1 i) (s-d)))<
   udw wY W s-udw wY (W-Mg) (s-d):=by
  rw[← Nat.cast_sum] at Lx
  exact_mod_cast Lx
 have hrk_le (i:I):Qc (m-Bj1 i) (s-d)≤Qc m s:=
  (u04 (s-d) (Nat.sub_le m (Bj1 i))).trans (FW2 m (Nat.sub_le s d))
 have IdM:Fintype.card I*Qc m s*(0+1)+0*(udw wY W s-udw wY (W-Mg) (s-d))*(W/wY)<
   (udw wY W s-udw wY (W-Mg) (s-d))*(0+1)+
    (∑ i:I,Qc (m-Bj1 i) (s-d))*(0-0+1):=by
  have A4x:(∑ i:I,(Qc m s-Qc (m-Bj1 i) (s-d)))+
    (∑ i:I,Qc (m-Bj1 i) (s-d))=Fintype.card I*Qc m s:=by
   rw[← Finset.sum_add_distrib]
   calc
    ∑ i:I,((Qc m s-Qc (m-Bj1 i) (s-d))+Qc (m-Bj1 i) (s-d))
     =∑ _i:I,Qc m s:=Finset.sum_congr rfl fun i _=>Nat.sub_add_cancel (hrk_le i)
    _=Fintype.card I*Qc m s:=by simp
  omega
 have IdJ:∀ i:I,
   let Fi:=∑ e:UK wY Mg d,YS (fc e)*udF (C (BinaryIRSProfile.domain i)) (C (u i)) e.1
   Bj1 i≤m∧(Bj1 i<m→AHM Fi (Bj1 i)∧∃ p q,p+q=Bj1 i∧AVm Fi p q≠0):=by
  intro i;dsimp only[Bj1]
  refine ⟨Nat.min_le_right _ _,fun hlt=>?_⟩
  have hkm:k i<m:=by omega
  rw[Nat.min_eq_left hkm.le]
  exact ⟨(Bxx i).1,(Bxx i).2 hkm⟩
 obtain ⟨G,DIb,_,CyX,hGwdeg,_,hGZ,CDI,D2t,_,_,_,_⟩:=
  u9M.Jms BinaryIRSProfile.domain (fun i=>C (u i))
   (dy:=0) (AXI:=0) (AWW:=0) (by norm_num[wY]) hds le_rfl (by simp)
   (fun _=>by simp) fc CC3 Bp2 Bhf ByB Bj1 IdJ IdM
 let Φ:Nd (Polynomial K):=Polynomial.resultant XB G d s
 have Iuq:Φ≠0:=GAb XB G d s ADE Bhf hd1 CyX DIb CDI
 have GWW:Mg≤udo.CRE (AIs*wY) AGM:=by
  have IuT:(Mg:ℚ)*(AGM:ℚ)≤(AIs:ℚ)*(wY:ℚ):=by
   have P8:(0:ℚ)<(AGM:ℚ):=by exact_mod_cast Bu3
   exact (div_le_div_iff₀ BMh P8).mp ByD
  have hmul:Mg*AGM≤AIs*wY:=by exact_mod_cast IuT
  unfold udo.CRE
  exact (Nat.le_div_iff_mul_le Bu3).mpr (by omega)
 have EeA:ucT.Weighted.Vi Φ wY≤
   d*W+s*(udo.CRE (AIs*wY) AGM-d*(wY-1)):=
  (uu4 XB G wY Mg W d s ByB.le hGwdeg ARc).trans
   (Nat.add_le_add_left (Nat.mul_le_mul_left s (Nat.sub_le_sub_right GWW _)) _)
 have hB:Φ.natDegree≤ukI.GRi d m s AIs AGM:=by
  unfold ukI.GRi ukI.HRZ
  exact (ICn Φ wY (by norm_num[wY])).trans (Nat.div_le_div_right EeA)
 have hHZ:∀ j a,((Φ.coeff j).coeff a).natDegree≤0:=fun j a=>by
  have h:=G2B XB G d s 0 0 (unG CC3) hGZ j a
  omega
 have N1:ukI.GRi d m s AIs AGM≤1_500_000_000_000:=by
  exact (ukI.Mvi AM9).2
 have Dbr:(∅:Finset K).card+0<Fintype.card K:=by
  rw[Finset.card_empty,BF64.card_ext3];norm_num
 have Amv:∀ z ∉ (∅:Finset K),∀ P∈T,triEval Φ z P=0:=by
  intro z _ P hP
  have hFP:ABm (ZG XB z) P=0:=by
   have heq:ZG XB z=∑ e:UK wY Mg d,cC (WZ e)*ucS e.1:=by
    simpa [XB,fc] using ukB.usp fc z
   rw[heq];exact (hT P hP).2.2
  have hGz:ABm (ZG G z) P=0:=by
   refine D2t A (by unfold W A;have h1:1≤2*1476660*m:=Nat.le_trans (by decide) (Nat.mul_le_mul_left _ hm);omega)
    z P (hT P hP).1 (AGy u P) (hT P hP).2.1 (fun i hi=>by simpa [AGy] using (Finset.mem_filter.mp hi).2) hFP
  exact uxP XB G d s Bhf.le CyX (by omega) z P hFP hGz
 exact (uzo.count Φ Iuq 0 hHZ ∅ Dbr T Amv).trans (hB.trans N1)
end ProximityPrize.SubmissionBinaryLower.uACx
namespace ProximityPrize.SubmissionBinaryLower.uAYT
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq ucZ ucK
open ubx (A Tg udz uhQ)
open udD (VJ AtI umT
 PjZ CjZ BjZ uvj uvi uvh
 G2A ur6 uqg
 utk G3C G3B G3A HB5)
open uu6 (AGy)
open BCHKSSubstitutionVanish
open ueK
open urL (Buv)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
theorem uq6 {u:I→K} {AFP:Wa K}
  (f:Model u (fun _=>0) 1) (lift:f.F=AtI AFP):
  UT 1 f.F≤5:=by
 have zero:wYZ 0 f.F=0:=by rw[lift];exact uu5.u36 AFP
 have coeff:∀ k j i,(((f.F.coeff k).coeff j).coeff i).natDegree≤0:=
  unG zero.le
 rw[ujW]
 intro k j i UA
 have hkj:f.F.coeff k≠0:=fun h0=>UA (by simp[h0])
 have hk:k≤1:=(Polynomial.le_natDegree_of_ne_zero hkj).trans f.slope.le
 have hja:(f.F.coeff k).coeff j≠0:=fun h0=>UA (by simp[h0])
 have hj:j≤5:=(Polynomial.le_natDegree_of_ne_zero hja).trans (f.degree k)
 have DQS:=coeff k j i
 have h4:k=1→j≤4:=by
  intro hk1;subst hk1
  exact (Polynomial.le_natDegree_of_ne_zero hja).trans f.Uu.le
 rcases (show k=0∨k=1 by omega) with rfl | rfl
 ·omega
 ·have:=h4 rfl;omega
theorem M4q {u:I→K} {AFP:Wa K}
  (f:Model u (fun _=>0) 1) (lift:f.F=AtI AFP):
  wYZ 1 f.F≤192:=by
 have h5:=uq6 f lift
 rw[CLt]
 intro k j i UA
 have h:=(ujW 1 5 f.F).mp h5 k j i UA
 omega
theorem SLA {u:I→K} {AFP:Wa K}
  (f:Model u (fun _=>0) 1) (lift:f.F=AtI AFP)
  (Qm:578826≤ujq.Epk f)
  (S:Finset (K[X])) (deg:∀ P∈S,P.natDegree≤wY)
  (many:∀ P∈S,1476660≤(AGy u P).card)
  (roots:∀ P∈S,ABm AFP P=0):
  S.card≤31942:=by
 classical
 have MN:UT 1 f.F≤40*1:=(uq6 f lift).trans (by decide)
 obtain ⟨E,F,B,Bv8,sE,sF,sB,cF,charge⟩:=
  ujq.select (uc1.BO0 f) (uld.BW8 f)
   (uc1.ACC f) Qm
 have two (i:I) (hi:i∈E):f.k i=2:=(Finset.mem_filter.mp (sE hi)).2.1
 have eex (i:I) (hi:i∈E):yY f i:=(Finset.mem_filter.mp (sE hi)).2.2
 have one (i:I) (hi:i∈F):f.k i=1∧yY f i:=by
  have p:=sF hi
  change i∈Finset.univ.filter (fun j=>f.k j=1∧yY f j) at p
  exact (Finset.mem_filter.mp p).2
 have B89 (i:I) (hi:i∈B):f.k i=3:=(Finset.mem_filter.mp (sB hi)).2
 have bex (i:I) (hi:i∈B):yY f i:=uqz f i (B89 i hi)
 have ef:Disjoint E F:=Finset.disjoint_left.mpr fun i e h=>
  (by decide:(2:ℕ)≠1) ((two i e).symm.trans (one i h).1)
 have eb:Disjoint E B:=Finset.disjoint_left.mpr fun i e h=>
  (by decide:(2:ℕ)≠3) ((two i e).symm.trans (B89 i h))
 have fb:Disjoint F B:=Finset.disjoint_left.mpr fun i e h=>
  (by decide:(1:ℕ)≠3) ((one i e).1.symm.trans (B89 i h))
 let tails:=E ∪ F
 have tex (i:I) (hi:i∈tails):yY f i:=
  (Finset.mem_union.mp hi).elim (eex i) (fun h=>(one i h).2)
 choose tail tdegree tlead tform twitness using fun i:tails=>Jp9 f i.1 (tex i.1 i.2)
 let Tfun (i:I):Polynomial K[X]:=if h:i∈tails then tail ⟨i,h⟩ else 1
 have lookup (i:I) (h:i∈tails):Tfun i=tail ⟨i,h⟩:=dite_eq_left h
 have tn (i:I) (hi:i∈tails):Tfun i≠0:=by
  rw[lookup i hi];apply Polynomial.leadingCoeff_ne_zero.mp
  rw[tlead ⟨i,hi⟩];exact B4r f i (tex i hi)
 have tb (i:I) (hi:i∈tails):Buv (Tfun i) (ujq.Cw1 E i) (40*1):=by
  rw[lookup i hi]
  refine ⟨?_,u1F f i MN (tex i hi) _ (tform ⟨i,hi⟩)⟩
  by_cases e:i∈E
  ·simpa [ujq.Cw1,e,two i e] using tdegree ⟨i,hi⟩
  ·have ff:i∈F:=(Finset.mem_union.mp hi).resolve_left e
   simpa [ujq.Cw1,e,(one i ff).1] using tdegree ⟨i,hi⟩
 have DES:1*ujq.dG≤ujq.BLE 1:=by decide
 have width (i:I) (_:i∈tails):ujq.mG+(ujq.Cw1 E i+1)*ujq.BhV E i≤ujq.dG:=by
  unfold ujq.Cw1 ujq.BhV;split_ifs<;>decide
 have heightRoom (i:I) (_:i∈tails):40*1*ujq.BhV E i≤ujq.BLE 1-1*ujq.mG:=by
  unfold ujq.BhV;split_ifs<;>decide+kernel
 have MO:=ujq.dimension BinaryLargeGap.AsL 1 (Or.inl rfl) E F B ef eb fb Bv8 cF charge
 obtain ⟨G,Gn,Gd,Gz,Gspace,_,Gord,Gjet⟩:=
  uACt.interpolate BinaryIRSProfile.domain (Tg u (fun _=>0) 1)
   (ubx.ugF _ _ _) (ujq.ABd E F B) tails Tfun
   (ujq.Cw1 E) (ujq.BhV E) tn tb
   (by decide:1048575*ujq.dG≤ujq.WG) DES ujq.mG
   (fun i hi=>by unfold ujq.ABd;rw[if_pos (show i∈E∪F from hi)];omega) width heightRoom MO
 let ON:=tails ∪ B
 let L7:=ON.biUnion fun i=>(leading f i).roots.toFinset
 have Nz:L7.card≤578826*(40*1):=by
  calc
   L7.card
    ≤∑ i∈ON,(leading f i).roots.toFinset.card:=Finset.card_biUnion_le
   _≤∑ _i∈ON,(40*1):=by
     apply Finset.sum_le_sum;intro i hi
     exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (usK f MN i))
   _=ON.card*(40*1):=by simp
   _≤578826*(40*1):=Nat.mul_le_mul_right _
     ((Finset.card_union_le tails B).trans ((Nat.add_le_add_right (Finset.card_union_le E F) _).trans
      (by rcases charge with h | ⟨he,hh,hb⟩<;>omega)))
 have Dbr:L7.card+ujq.BLE 1<Fintype.card K:=by
  rw[BF64.card_ext3]
  exact (Nat.add_le_add_right Nz _).trans_lt (by norm_num)
 have Ife:2362*289413≤(∑ i∈tails,ujq.BhV E i)+7086*B.card:=by
  change 2362*289413≤(∑ i∈E ∪ F,ujq.BhV E i)+7086*B.card
  rw[Finset.sum_union ef]
  have ee:(∑ i∈E,ujq.BhV E i)=2362*E.card:=by
   rw[show 2362*E.card=∑ _i∈E,2362 by simp[nsmul_eq_mul,Nat.mul_comm]]
   exact Finset.sum_congr rfl fun i h=>by simp[ujq.BhV,h]
  have ff:(∑ i∈F,ujq.BhV E i)=1181*F.card:=by
   rw[show 1181*F.card=∑ _i∈F,1181 by simp[nsmul_eq_mul,Nat.mul_comm]]
   apply Finset.sum_congr rfl;intro i hi
   have n:i ∉ E:=fun h=>Finset.disjoint_left.mp ef h hi
   simp[ujq.BhV,n]
  rw[ee,ff]
  rcases charge with h | ⟨he,hh,hb⟩<;>omega
 have Amv:∀ z ∉ L7,∀ P∈S,triEval G z P=0:=by
  intro z hz P hP
  have safe (i:I) (hi:i∈ON):(leading f i).eval z≠0:=by
   intro h0
   have hex:yY f i:=(Finset.mem_union.mp hi).elim (tex i) (bex i)
   exact hz (Finset.mem_biUnion.mpr ⟨i,hi,
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (B4r f i hex)).mpr h0)⟩)
  have Mc:ABm (ZG f.F z) P=0:=by
   rw[lift,umT];exact roots P hP
  have on (i:I) (hi:i∈AGy u P):
    P.eval (BinaryIRSProfile.domain i)=(Tg u (fun _=>0) 1 i).eval z:=by
   rw[udz];simpa using (Finset.mem_filter.mp hi).2
  have I6m:B ⊆ AGy u P:=by
   intro i hi
   refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
   simpa using ura f i (B89 i hi) z (safe i (Finset.mem_union_right _ hi)) P Mc
  have AUr (i:I) (hi:i∈tails) (no:i ∉ AGy u P):
    ((Tfun i).map (evalRingHom z)).eval (P.eval (BinaryIRSProfile.domain i)-(Tg u (fun _=>0) 1 i).eval z)=0:=by
   rw[lookup i hi,udz]
   rcases (twitness ⟨i,hi⟩ z (safe i (Finset.mem_union_left _ hi))).2 P Mc with matchFit | KG
   ·exact False.elim (no (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using matchFit⟩))
   ·exact KG
  have load:ujq.WG<ujq.mG*(AGy u P).card+
    (∑ i∈tails,ujq.BhV E i)+7086*B.card:=by
   rw[add_assoc]
   exact (by decide:ujq.WG<ujq.mG*1476660+2362*289413).trans_le
    (Nat.add_le_add (Nat.mul_le_mul_left ujq.mG (many P hP)) Ife)
  exact uACt.Bx1 BinaryIRSProfile.domain (Tg u (fun _=>0) 1) G z P
   ujq.mG 7086 ujq.WG (AGy u P) tails B I6m Tfun
   (ujq.BhV E) on Gord Gjet AUr (Gspace z P (deg P hP)) load
 exact ((uzo.count G Gn (ujq.BLE 1) Gz L7 Dbr S Amv).trans Gd).trans (by decide)
end ProximityPrize.SubmissionBinaryLower.uAYT
section
/-! The constant-family scalar escape and AAq-block arguments from the 64.19
scalar-list proof,using the 64.30 gate and LEt interfaces. -/
namespace ProximityPrize.SubmissionBinaryLower.uACx
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq ucZ ucK
open ubx (A Tg udz uhQ)
open udD (VJ AtI umT
 PjZ CjZ BjZ uvj uvi uvh
 G2A ur6 uqg
 utk G3C G3B G3A HB5)
open uu6 (AGy)
open ucb
open ubY
open ucB (KT iV)
open BCHKSSubstitutionVanish uwP
open ueK
open urL (Buv)
open uAYT (uq6 M4q)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
private lemma Md {R:Type*} [CommRing R] [IsDomain R] [CharP R 2]
  {P1 C1 B1 P2 C2 B2 p1 c1 b1 p2 c2 b2:R}
  (Qr:p1*P1+c1*C1+b1*B1=0) (UJ:p1*P2+c1*C2+b1*B2=0)
  (Pb:p2*P1+c2*C1+b2*B1=0) (YH:p2*P2+c2*C2+b2*B2=0)
  (hΔ:C1*B2+C2*B1≠0):
  p1*c2=p2*c1∧p1*b2=p2*b1:=by
 have h2:(2:R)=0:=CharTwo.two_eq_zero
 have hc1:c1*(C1*B2+C2*B1)=p1*(P1*B2+P2*B1):=by
  linear_combination B2*Qr+B1*UJ-(p1*(P1*B2+P2*B1)+b1*B1*B2)*h2
 have hc2:c2*(C1*B2+C2*B1)=p2*(P1*B2+P2*B1):=by
  linear_combination B2*Pb+B1*YH-(p2*(P1*B2+P2*B1)+b2*B1*B2)*h2
 have hb1:b1*(C1*B2+C2*B1)=p1*(P1*C2+P2*C1):=by
  linear_combination C2*Qr+C1*UJ-(p1*(P1*C2+P2*C1)+c1*C1*C2)*h2
 have hb2:b2*(C1*B2+C2*B1)=p2*(P1*C2+P2*C1):=by
  linear_combination C2*Pb+C1*YH-(p2*(P1*C2+P2*C1)+c2*C1*C2)*h2
 constructor
 ·apply mul_right_cancel₀ hΔ
  calc
   p1*c2*(C1*B2+C2*B1)=p1*(c2*(C1*B2+C2*B1)):=by ring
   _=p1*(p2*(P1*B2+P2*B1)):=by rw[hc2]
   _=p2*(p1*(P1*B2+P2*B1)):=by ring
   _=p2*(c1*(C1*B2+C2*B1)):=by rw[← hc1]
   _=p2*c1*(C1*B2+C2*B1):=by ring
 ·apply mul_right_cancel₀ hΔ
  calc
   p1*b2*(C1*B2+C2*B1)=p1*(b2*(C1*B2+C2*B1)):=by ring
   _=p1*(p2*(P1*C2+P2*C1)):=by rw[hb2]
   _=p2*(p1*(P1*C2+P2*C1)):=by ring
   _=p2*(b1*(C1*B2+C2*B1)):=by rw[← hb1]
   _=p2*b1*(C1*B2+C2*B1):=by ring
private lemma Q0 {R:Type*} [CommRing R] [CharP R 2]
  (P0 P1 P2 C0 C1 C2 B0 B1 B2:R)
  (CfD:P0*C1*B2+C0*B1*P2+B0*P1*C2+P2*C1*B0+C2*B1*P0+B2*P1*C0=0):
  let P:Fin 3→R:=![P0,P1,P2]
  let C:Fin 3→R:=![C0,C1,C2]
  let B:Fin 3→R:=![B0,B1,B2]
  ∀ r1 r2 j:Fin 3,
   (C r1*B r2+C r2*B r1)*P j+
   (P r1*B r2+P r2*B r1)*C j+
   (P r1*C r2+P r2*C r1)*B j=0:=by
 have h2:(2:R)=0:=CharTwo.two_eq_zero
 intro P C B r1 r2 j
 by_cases UJ:r1=r2
 ·subst UJ;simp only[CharTwo.add_self_eq_zero,zero_mul]
 ·by_cases hj1:j=r1
  ·rw[hj1];linear_combination (P r1*C r1*B r2+P r1*C r2*B r1+P r2*C r1*B r1)*h2
  ·by_cases hj2:j=r2
   ·rw[hj2];linear_combination (P r2*C r1*B r2+P r2*C r2*B r1+P r1*C r2*B r2)*h2
   ·fin_cases r1<;>fin_cases r2<;>fin_cases j<;>
     try (exfalso;first | exact UJ rfl | exact hj1 rfl | exact hj2 rfl)
    all_goals (dsimp[P,C,B];linear_combination CfD)
private lemma Q1 {R:Type*} [CommRing R] [CharP R 2] (M:Matrix (Fin 3) (Fin 3) R):
  M.det=
   M 0 0*M 1 1*M 2 2+M 0 1*M 1 2*M 2 0+M 0 2*M 1 0*M 2 1+
   M 2 0*M 1 1*M 0 2+M 2 1*M 1 2*M 0 0+M 2 2*M 1 0*M 0 1:=by
 rw[Matrix.det_fin_three]
 have h2:(2:R)=0:=CharTwo.two_eq_zero
 linear_combination -(M 0 0*M 1 2*M 2 1+M 0 1*M 1 0*M 2 2+M 0 2*M 1 1*M 2 0)*h2
private theorem Mo (D:Mt)
  (load:2*D.Mg-6*wY+2<∑ i∈D.Az,2*D.k i):
  ∃ j:Fin 3,D.Cj j*D.Bj 2+D.Cj 2*D.Bj j≠0:=by
 by_contra! h
 have Gpl:D.Bj 2≠0∨D.Cj 2≠0:=by
  by_contra! A3f;apply D.ucc;unfold Mt.gj
  rw[A3f.1,A3f.2,Polynomial.zero_comp,mul_zero,add_zero]
 let g:=EuclideanDomain.gcd (D.Bj 2) (D.Cj 2)
 have BML:g≠0:=fun hz=>Gpl.elim (fun x=>x (EuclideanDomain.gcd_eq_zero_iff.mp hz).1)
  (fun x=>x (EuclideanDomain.gcd_eq_zero_iff.mp hz).2)
 obtain ⟨c,hc⟩:=EuclideanDomain.gcd_dvd_left (D.Bj 2) (D.Cj 2)
 obtain ⟨b,hb⟩:=EuclideanDomain.gcd_dvd_right (D.Bj 2) (D.Cj 2)
 have ne:c≠0∨b≠0:=by
  rcases Gpl with hB | hC
  ·left;intro z;exact hB (by rw[hc,z,mul_zero])
  ·right;intro z;exact hC (by rw[hb,z,mul_zero])
 have WU:∀ d:K[X],d∣c→d∣b→IsUnit d:=by
  intro d dc db
  have d1:g*d∣D.Bj 2:=by rw[hc];exact mul_dvd_mul_left g dc
  have d2:g*d∣D.Cj 2:=by rw[hb];exact mul_dvd_mul_left g db
  obtain ⟨v,hv⟩:=EuclideanDomain.dvd_gcd d1 d2
  exact isUnit_iff_exists_inv.mpr ⟨v,mul_left_cancel₀ BML (by
   calc
    g*(d*v)=g*d*v:=by ring
    _=g:=hv.symm
    _=g*1:=(mul_one g).symm)⟩
 have syz:∀ j:Fin 3,c*D.Cj j+b*D.Bj j=0:=by
  intro j;apply mul_left_cancel₀ BML;rw[mul_zero]
  calc
   _=(g*c)*D.Cj j+(g*b)*D.Bj j:=by ring
   _=D.Cj j*D.Bj 2+D.Cj 2*D.Bj j:=by rw[← hc,← hb];ring
   _=0:=h j
 exact uzq.Jsq D load ne WU syz
private theorem Q4 {Kc Kl:I→K} {q:ℕ}
  (f:Model Kc Kl q) (AAq:wYZ q f.F≤1902) (upper:f.WF<5872020)
  (S:Finset K) (S3:5706<S.card) (P:K→K[X]) (Az:K→Finset I)
  (d:∀ z∈S,yK f z (P z) (Az z))
  (GWL:3*f.WF-8*wY+1<2*(∑ i:I,Mt.CWu (f.k i)))
  (O1:∀ z∈S,VJ f.WF f.k (Az z)<82995):
  ∃ (Q:Nd (Polynomial K)) (AS6:Finset K),
   Q≠0∧Q.natDegree≤1∧(∀ j a,((Q.coeff j).coeff a).natDegree≤3804)∧
   AS6.card≤3804∧
   ∀ z (hz:z∈S),z ∉ AS6→GSJ (d z hz).D→triEval Q z (P z)=0:=by
 classical
 let MZ:Matrix (Fin 3) (Fin 3) (K[X][X]):=Matrix.of fun j c=>
  match c with
  | ⟨0,_⟩=>PjZ f.fc j
  | ⟨1,_⟩=>CjZ f.fc j
  | ⟨2,_⟩=>BjZ f.fc j
 have cc:∀ e:UK wY f.WF 1,(f.fc e).natDegree≤1902:=by
  intro e
  by_cases nz:f.fc e=0
  ·simp[nz]
  have h:=F9W (by decide:0<wY) f.fc
   (show wYZ q (∑ e,cC (f.fc e)*ucS e.1)≤1902 by rw[← f.eq];exact AAq) e nz
  omega
 have pmap (z:K) (hz:z∈S) (j:Fin 3):=LRw f.fc j z (d z hz).D (d z hz).weight (d z hz).coord
 have cmap (z:K) (hz:z∈S) (j:Fin 3):=LRv f.fc j z (d z hz).D (d z hz).weight (d z hz).coord
 have bmap (z:K) (hz:z∈S) (j:Fin 3):=LRu f.fc j z (d z hz).D (d z hz).weight (d z hz).coord
 have mmap (z:K) (hz:z∈S):MZ.det.map (evalRingHom z)=(d z hz).D.DIL:=by
  rw[← Polynomial.coe_mapRingHom,RingHom.map_det (mapRingHom (evalRingHom z)) MZ]
  unfold Mt.DIL Mt.EqK
  congr 1;apply Matrix.ext;intro i j
  fin_cases j
  ·exact pmap z hz i
  ·exact cmap z hz i
  ·exact bmap z hz i
 have allDet (z:K) (hz:z∈S):(d z hz).D.DIL=0:=by
  apply uzq.Ibv;rwa [(d z hz).weight,(d z hz).orders]
 have I7U:MZ.det=0:=by
  by_contra det
  have Kw (a:ℕ):(MZ.det.coeff a).natDegree≤3*1902:=by
   rw[Matrix.det_apply,finsetSum_coeff]
   refine (natDegree_sum_le _ _).trans (Finset.sup_le fun σ _=>?_)
   dsimp only[Function.comp_apply]
   have sm (v:ℤˣ) (p:K[X][X]):((v • p).coeff a).natDegree≤(p.coeff a).natDegree:=by
    rw[Units.smul_def];rcases Int.units_eq_one_or v with rfl | rfl<;>simp
   refine (sm _ _).trans ?_
   refine (G2A Finset.univ (fun i=>MZ (σ i) i) 1902 (fun i _ b=>?_) a).trans (by simp)
   dsimp only[MZ,Matrix.of_apply]
   fin_cases i
   ·exact uvj f.fc cc _ b
   ·exact uvi f.fc cc _ b
   ·exact uvh f.fc cc _ b
  have cnt:=uqg MZ.det det Kw S
  have oY:(S.filter fun z=>MZ.det.map (evalRingHom z)=0)=S:=by
   ext z;simp only[Finset.mem_filter,and_iff_left_iff_imp]
   intro hz;exact (mmap z hz).trans (allDet z hz)
  rw[oY] at cnt;omega
 obtain ⟨AF7,BIn⟩:=Finset.card_pos.mp (by omega:0<S.card)
 have rep:2*(d AF7 BIn).D.Mg-6*wY+2<∑ i∈(d AF7 BIn).D.Az,2*(d AF7 BIn).D.k i:=by
  apply IBX
  ·rw[(d AF7 BIn).weight];exact upper
  ·rw[(d AF7 BIn).weight,(d AF7 BIn).orders,(d AF7 BIn).ARs];exact O1 AF7 BIn
 obtain ⟨AIo,minor⟩:=Mo (d AF7 BIn).D rep
 let pZ:=CjZ f.fc AIo*BjZ f.fc 2+CjZ f.fc 2*BjZ f.fc AIo
 let cZ:=PjZ f.fc AIo*BjZ f.fc 2+PjZ f.fc 2*BjZ f.fc AIo
 let bZ:=PjZ f.fc AIo*CjZ f.fc 2+PjZ f.fc 2*CjZ f.fc AIo
 have map_p (z:K) (hz:z∈S):pZ.map (evalRingHom z)=
   (d z hz).D.Cj AIo*(d z hz).D.Bj 2+(d z hz).D.Cj 2*(d z hz).D.Bj AIo:=by
  simp only[pZ,Polynomial.map_add,Polynomial.map_mul,cmap z hz,bmap z hz]
 have pn:pZ≠0:=fun z=>by
  have e:=map_p AF7 BIn;rw[z,Polynomial.map_zero] at e;exact minor e.symm
 have pb (i:ℕ):(pZ.coeff i).natDegree≤2*1902:=by
  unfold pZ;rw[Polynomial.coeff_add]
  exact (natDegree_add_le _ _).trans (max_le
   (ur6 (uvi f.fc cc AIo) (uvh f.fc cc 2) i)
   (ur6 (uvi f.fc cc 2) (uvh f.fc cc AIo) i))
 have cb (i:ℕ):(cZ.coeff i).natDegree≤2*1902:=by
  unfold cZ;rw[Polynomial.coeff_add]
  exact (natDegree_add_le _ _).trans (max_le
   (ur6 (uvj f.fc cc AIo) (uvh f.fc cc 2) i)
   (ur6 (uvj f.fc cc 2) (uvh f.fc cc AIo) i))
 have bb (i:ℕ):(bZ.coeff i).natDegree≤2*1902:=by
  unfold bZ;rw[Polynomial.coeff_add]
  exact (natDegree_add_le _ _).trans (max_le
   (ur6 (uvj f.fc cc AIo) (uvi f.fc cc 2) i)
   (ur6 (uvj f.fc cc 2) (uvi f.fc cc AIo) i))
 have syz (j:Fin 3):pZ*PjZ f.fc j+cZ*CjZ f.fc j+bZ*BjZ f.fc j=0:=by
  have sum:=Q1 MZ;rw[I7U] at sum
  have h:=Q0
   (PjZ f.fc 0) (PjZ f.fc 1) (PjZ f.fc 2)
   (CjZ f.fc 0) (CjZ f.fc 1) (CjZ f.fc 2)
   (BjZ f.fc 0) (BjZ f.fc 1) (BjZ f.fc 2) (by simpa [MZ] using sum.symm) AIo 2
  have pe (i:Fin 3):(![PjZ f.fc 0,PjZ f.fc 1,PjZ f.fc 2]:Fin 3→_) i=PjZ f.fc i:=by fin_cases i<;>rfl
  have ce (i:Fin 3):(![CjZ f.fc 0,CjZ f.fc 1,CjZ f.fc 2]:Fin 3→_) i=CjZ f.fc i:=by fin_cases i<;>rfl
  have be (i:Fin 3):(![BjZ f.fc 0,BjZ f.fc 1,BjZ f.fc 2]:Fin 3→_) i=BjZ f.fc i:=by fin_cases i<;>rfl
  simpa [pZ,cZ,bZ,pe,ce,be] using h j
 let Q:=utk pZ cZ bZ
 let AS6:=S.filter fun z=>pZ.map (evalRingHom z)=0
 have ep:AS6.card≤3804:=uqg pZ pn pb S
 refine ⟨Q,AS6,G3C pn,G3B pZ cZ bZ,
  G3A pb cb bb,ep,?_⟩
 intro z hz out es
 obtain ⟨p,c,b,pne,_,s,zero⟩:=es
 have pzn:pZ.map (evalRingHom z)≠0:=fun h=>out (Finset.mem_filter.mpr ⟨hz,h⟩)
 change triEval (utk pZ cZ bZ) z (P z)=0
 rw[HB5]
 have ms (j:Fin 3):pZ.map (evalRingHom z)*(d z hz).D.Pj j+
   cZ.map (evalRingHom z)*(d z hz).D.Cj j+bZ.map (evalRingHom z)*(d z hz).D.Bj j=0:=by
  have h:=congrArg (Polynomial.map (evalRingHom z)) (syz j)
  simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_zero,pmap z hz,cmap z hz,bmap z hz] using h
 have ⟨cp,bp⟩:=Md (ms AIo) (ms 2) (s AIo) (s 2) (by rwa [map_p z hz] at pzn)
 have n:p.comp (X^2)≠0:=fun e=>pne ((uhb _).mp e)
 apply mul_left_cancel₀ n;rw[mul_zero]
 have c2:(pZ.map (evalRingHom z)).comp (X^2)*c.comp (X^2)=
   p.comp (X^2)*(cZ.map (evalRingHom z)).comp (X^2):=by rw[← mul_comp,← mul_comp,cp]
 have b2:(pZ.map (evalRingHom z)).comp (X^2)*b.comp (X^2)=
   p.comp (X^2)*(bZ.map (evalRingHom z)).comp (X^2):=by rw[← mul_comp,← mul_comp,bp]
 have e:p.comp (X^2)*P z+b.comp (X^2)+X*c.comp (X^2)=0:=by
  rw[← (d z hz).message];exact zero
 linear_combination (pZ.map (evalRingHom z)).comp (X^2)*e-b2-X*c2
def u58 (u:I→K) (P:K[X]):Prop:=(AGy u P).card<1483005
--A supporting line for the number of ordered DcD. The two adjacent
--integers give equality. Summing this bound keeps the diagonal correction.
private theorem Q7 (m:ℕ):
    4556*m≤m*(m-1)+2278*2279:=by
  rcases le_or_gt m 2278 with h | h
  · have Dbp:=Nat.mul_le_mul_right (2279-m) h
    rw [Nat.mul_sub,Nat.mul_sub] at Dbp
    have hm:m*m≤2278*m:=Nat.mul_le_mul_right m h
    have Lg:m*2279=2279*m:=Nat.mul_comm _ _
    rw [Nat.mul_sub_one]
    omega
  · have hmul:=Nat.mul_le_mul_right (m-2279) (show 2278≤m by omega)
    rw [Nat.mul_sub,Nat.mul_sub] at hmul
    have hm:2279*m≤m*m:=Nat.mul_le_mul_right m (by omega)
    have Lg:m*2279=2279*m:=Nat.mul_comm _ _
    rw [Nat.mul_sub_one]
    omega
theorem SLX (u:I→K) (S:Finset (K[X]))
  (deg:∀ P∈S,P.natDegree≤wY) (many:∀ P∈S,1483005≤(AGy u P).card):
  S.card≤3221:=by
 classical
 --Any larger set contains exactly 3222 Ftk,so only one slope is Dn6.
 by_contra h
 obtain ⟨U,sub,size⟩:=Finset.exists_subset_card_eq (s:=S) (show 3222≤S.card by omega)
 have AEq:∀ P∈U,P.natDegree≤wY:=fun P hP=>deg P (sub hP)
 have Pe:∀ P∈U,1483005≤(AGy u P).card:=fun P hP=>many P (sub hP)
 clear h deg many sub S

 let m (i:I):ℕ:=(U.filter fun P=>P.eval (BinaryIRSProfile.domain i)=u i).card
 have Nn:∑ i:I,m i=∑ P∈U,(AGy u P).card:=by
  simp only[m,AGy,Finset.card_eq_sum_ones,Finset.sum_filter]
  rw[Finset.sum_comm]
 have P5:1483005*U.card≤∑ i:I,m i:=by
  rw[Nn]
  calc
   1483005*U.card=∑ _P∈U,1483005:=by simp[Nat.mul_comm]
   _≤∑ P∈U,(AGy u P).card:=Finset.sum_le_sum Pe
 have hpair_each (P Q:K[X]) (hP:P∈U) (hQ:Q∈U) (UA:P≠Q):
   (Finset.univ.filter fun i:I=>P.eval (BinaryIRSProfile.domain i)=u i∧
    Q.eval (BinaryIRSProfile.domain i)=u i).card≤wY:=by
  have Ed5:P-Q≠0:=sub_ne_zero.mpr UA
  have Nt:(P-Q).natDegree≤wY:=
   (Polynomial.natDegree_sub_le P Q).trans (max_le (AEq P hP) (AEq Q hQ))
  let F:=Finset.univ.filter fun i:I=>P.eval (BinaryIRSProfile.domain i)=u i∧
   Q.eval (BinaryIRSProfile.domain i)=u i
  have Py:F.image BinaryIRSProfile.domain ⊆ (P-Q).roots.toFinset:=by
   intro x hx
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hx
   have ⟨hp,hq⟩:=(Finset.mem_filter.mp hi).2
   rw[Multiset.mem_toFinset,Polynomial.mem_roots Ed5,Polynomial.IsRoot.def,
    Polynomial.eval_sub,hp,hq,sub_self]
  calc
   F.card=(F.image BinaryIRSProfile.domain).card:=
     (Finset.card_image_of_injective F BinaryIRSProfile.domain.injective).symm
   _≤(P-Q).roots.toFinset.card:=Finset.card_le_card Py
   _≤(P-Q).roots.card:=Multiset.toFinset_card_le _
   _≤(P-Q).natDegree:=Polynomial.card_roots' _
   _≤wY:=Nt
 have Lq:∑ i:I,m i*(m i-1)≤U.card*(U.card-1)*wY:=by
  let offDiag:=U.offDiag
  have h1 (i:I):m i*(m i-1)=
    (offDiag.filter fun pq=>pq.1.eval (BinaryIRSProfile.domain i)=u i∧
     pq.2.eval (BinaryIRSProfile.domain i)=u i).card:=by
   let Fi:=U.filter fun P=>P.eval (BinaryIRSProfile.domain i)=u i
   have AeP:Fi.offDiag.card=m i*m i-m i:=Finset.offDiag_card (s:=Fi)
   have heq:Fi.offDiag=offDiag.filter fun pq=>
     pq.1.eval (BinaryIRSProfile.domain i)=u i∧pq.2.eval (BinaryIRSProfile.domain i)=u i:=by
    ext ⟨P,Q⟩
    simp only[Fi,offDiag,Finset.mem_offDiag,Finset.mem_filter]
    constructor
    ·rintro ⟨⟨hP,hp⟩,⟨hQ,hq⟩,UA⟩;exact ⟨⟨hP,hQ,UA⟩,hp,hq⟩
    ·rintro ⟨⟨hP,hQ,UA⟩,hp,hq⟩;exact ⟨⟨hP,hp⟩,⟨hQ,hq⟩,UA⟩
   rw[← heq,AeP,Nat.mul_sub_one]
  simp_rw[h1]
  have Lg:(∑ i:I,(offDiag.filter fun pq=>
     pq.1.eval (BinaryIRSProfile.domain i)=u i∧pq.2.eval (BinaryIRSProfile.domain i)=u i).card)=
    ∑ pq∈offDiag,(Finset.univ.filter fun i:I=>
     pq.1.eval (BinaryIRSProfile.domain i)=u i∧pq.2.eval (BinaryIRSProfile.domain i)=u i).card:=by
   simp only[Finset.card_eq_sum_ones,Finset.sum_filter];rw[Finset.sum_comm]
  rw[Lg]
  calc
   ∑ pq∈offDiag,(Finset.univ.filter fun i:I=>
      pq.1.eval (BinaryIRSProfile.domain i)=u i∧pq.2.eval (BinaryIRSProfile.domain i)=u i).card
    ≤∑ _pq∈offDiag,wY:=Finset.sum_le_sum fun pq hpq=>by
     obtain ⟨h1',h2',UA⟩:=Finset.mem_offDiag.mp hpq
     exact hpair_each pq.1 pq.2 h1' h2' UA
   _=offDiag.card*wY:=by simp
   _=U.card*(U.card-1)*wY:=by rw[Finset.offDiag_card (s:=U),Nat.mul_sub_one]
 have budget:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>Q7 (m i)
 rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,BinaryIRSProfile.card_index,
     smul_eq_mul,← Finset.mul_sum] at budget
 rw [size] at P5 Lq
 change (∑ i:I,m i*(m i-1))≤3222*(3222-1)*1048575 at Lq
 omega
theorem Sxh [ProximityPrize.SubmissionBinaryLower.ucl.CLh] [ProximityPrize.SubmissionBinaryLower.T60.CiH] (core:DY3)
  {u:I→K} {AFP:Wa K} (f:Model u (fun _=>0) 1)
  (lift:f.F=AtI AFP)
  (lo:5242874≤f.WF) (hi:f.WF<5872020)
  (charge:uc1.charge f<289413)
  (S:Finset (K[X]))
  (deg:∀ P∈S,P.natDegree≤wY)
  (many:∀ P∈S,A≤(AGy u P).card)
  (roots:∀ P∈S,ABm AFP P=0)
  (O1:∀ P∈S,VJ f.WF f.k (AGy u P)<(if ul9.Cw6 f.WF f.k then 82995 else 92900))
  (Frx:428600≤f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1→∀ P∈S,VJ f.WF f.k (AGy u P)+(((AGy u P).card-1476660:ℕ):ℤ)<((if 541200≤f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1 then (46016-((min 8300 (3*((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-541200)/10):ℕ):ℤ)-(ucg.count f.k 3:ℤ)/204) else (55638-(ucg.count f.k 3:ℤ)/40-((min 16800 (((f.WF-5242874+4*ucg.count f.k 0+2*ucg.count f.k 1)-428600)/5):ℕ):ℤ)))-(ucg.count f.k 3:ℤ)/3))
  (shell:∀ P∈S,u58 u P):
  S.card≤8_000_000_000_000_001:=by
 classical
 have AAq:wYZ 1 f.F≤1902:=(M4q f lift).trans (by decide)
 have ht:UT 1 f.F<42*1:=(uq6 f lift).trans_lt (by decide)
 have Ln:UT 1 f.F<106*1:=ht.trans_le (by decide)
 by_contra EeD
 obtain ⟨T,hTsub,LR⟩:=Finset.exists_subset_card_eq (show 8_000_000_000_000_002≤S.card by omega)
 let M:ℕ:=6_000_000_000_000_000_000
 have N9:T.card*M≤Fintype.card K:=by rw[LR,BF64.card_ext3];norm_num[M]
 obtain ⟨B,K2,hBcard,hBconst⟩:=SCM T M N9
 let Sz:Finset K:=T.biUnion B
 let Az:K→Finset I:=fun z=>AGy u (K2 z)
 have hmemT (z:K) (hz:z∈Sz):K2 z∈T:=by
  obtain ⟨P,hP,K9⟩:=Finset.mem_biUnion.mp hz;rwa [hBconst P hP z K9]
 have hmemS (z:K) (hz:z∈Sz):K2 z∈S:=hTsub (hmemT z hz)
 have hpd (z:K) (hz:z∈Sz):(K2 z).natDegree≤wY:=deg _ (hmemS z hz)
 have Amv (z:K) (hz:z∈Sz):ABm (ZG f.F z) (K2 z)=0:=by
  rw[lift,umT];exact roots _ (hmemS z hz)
 have hpa (z:K) (hz:z∈Sz):A≤(Az z).card:=many _ (hmemS z hz)
 have BSG (z:K) (_:z∈Sz) (i:I):
   i∈Az z↔(K2 z).eval (BinaryIRSProfile.domain i)=u i+z^1*0:=by simp[Az,AGy]
 have hgapz (z:K) (hz:z∈Sz):VJ f.WF f.k (Az z)<(if ul9.Cw6 f.WF f.k then 82995 else 92900):=O1 _ (hmemS z hz)
 have hlowfit (z:K) (hz:z∈Sz):(Az z).card<1483005:=
  shell _ (hmemS z hz)
 obtain ⟨E_ret,hEret_card,hsupply⟩:=
  M4S (Or.inl rfl) f lo hi.le AAq (by omega) Sz K2 Az hpd Amv hpa BSG
 let B1 (P:K[X]):Finset K:=B P \ E_ret
 have M8:T.biUnion B1=Sz \ E_ret:=by
  ext z;simp only[B1,Sz,Finset.mem_biUnion,Finset.mem_sdiff]
  constructor
  ·rintro ⟨P,hP,K9,hzE⟩;exact ⟨⟨P,hP,K9⟩,hzE⟩
  ·rintro ⟨⟨P,hP,K9⟩,hzE⟩;exact ⟨P,hP,K9,hzE⟩
 let L5:ℕ:=5_940_000_000_000_000_000*1-500_000_000*1
 have hB1size (P:K[X]) (hP:P∈T):L5<(B1 P).card:=by
  have h1:(B P).card≤(B1 P).card+E_ret.card:=Finset.card_le_card_sdiff_add_card
  have h2:=hBcard P hP
  unfold L5 M at*;omega
 have lowGap44 (z:K) (hz:z∈Sz \ E_ret):VJ f.WF f.k (Az z)<(if ul9.Cw6 f.WF f.k then 82995 else 92900):=
  hgapz z (Finset.mem_sdiff.mp hz).1
 rcases My0 (Or.inl rfl) f lo hi AAq ht.le charge
   (Sz \ E_ret) K2 Az hsupply lowGap44 with RA | ⟨lowGap,Wv,CiX,CiD,Sk⟩
 ·rw[← M8] at RA
  have P6:L5<Fintype.card K:=by rw[BF64.card_ext3];unfold L5;norm_num
  have hbound:=M4m P6 T B1 hB1size K2
   (fun P hP z hz=>hBconst P hP z (Finset.mem_sdiff.mp hz).1) Az RA
  unfold L5 at hbound;omega
 ·let D (z:K) (hz:z∈Sz \ E_ret):=Classical.choice (hsupply z hz)
  obtain ⟨P1,hP1⟩:=Finset.card_pos.mp (by omega:0<T.card)
  have dense (z:K) (hz:z∈Sz \ E_ret):=
   Mv2 (D z hz) CiD (lowGap z hz)
  have N6:5706<(Sz \ E_ret).card:=by
   have AQ2:B1 P1 ⊆ Sz \ E_ret:=by rw[← M8];exact Finset.subset_biUnion_of_mem B1 hP1
   have:=hB1size P1 hP1;have:=Finset.card_le_card AQ2;unfold L5 at*;omega
  obtain ⟨Q_esc,AS6,hQesc_ne,hQesc_deg,hQesc_H,hE0_card,hEsc_van⟩:=
   Q4 f AAq hi (Sz \ E_ret) N6 K2 Az D CiX.oA
    lowGap
  obtain ⟨den,ED,red,hED_card,stays⟩:=IEp f Wv.A2j Ln
  obtain ⟨EJ,hEJ_card,cleanJet⟩:=uqb.M5r f Ln.le
  obtain ⟨EM,hEM_card,cleanMid⟩:=M5s f Ln.le
  obtain ⟨EO,hEO_card,cleanOut⟩:=uiU.ready f (by have:=Wv.A2j;omega) ht.le
  let K5:Finset K:=E_ret ∪ (ED ∪ (EJ ∪ (EM ∪ (EO ∪ AS6))))
  have RK:K5.card≤2_600_000_000:=by
   have h1:=(Finset.card_union_le E_ret _).trans
    (Nat.add_le_add_left ((Finset.card_union_le ED _).trans
     (Nat.add_le_add_left ((Finset.card_union_le EJ _).trans
      (Nat.add_le_add_left ((Finset.card_union_le EM _).trans
       (Nat.add_le_add_left (Finset.card_union_le EO AS6) EM.card)) EJ.card)) ED.card)) E_ret.card)
   change K5.card≤_ at h1;omega
  let ByY:Finset K:=(Sz \ E_ret).filter fun z=>triEval Q_esc z (K2 z)=0
  let L6:Finset (K[X]):=T.filter fun P=>3804<(B P ∩ ByY).card
  have Rf:L6.card≤1:=by
   have AQ2:L6 ⊆ T.filter fun P=>∃ Tz:Finset K,3804<Tz.card∧∀ z∈Tz,triEval Q_esc z P=0:=by
    intro P hP;obtain ⟨K3,Bdr⟩:=Finset.mem_filter.mp hP
    refine Finset.mem_filter.mpr ⟨K3,B P ∩ ByY,Bdr,?_⟩
    intro z hz;rw[← hBconst P K3 z (Finset.mem_inter.mp hz).1]
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp hz).2).2
   exact (Finset.card_le_card AQ2).trans
    (M4n Q_esc 1 3804 hQesc_ne hQesc_deg hQesc_H (by rw[BF64.card_ext3];norm_num) T)
  let T':Finset (K[X]):=T \ L6
  have HXB:8_000_000_000_000_001≤T'.card:=by
   have h1:=Finset.card_le_card_sdiff_add_card (s:=T) (t:=L6)
   change T.card≤T'.card+L6.card at h1;omega
  let U_P (P:K[X]):Finset K:=(B P \ K5) \ ByY
  let K7:ℕ:=5_940_000_000_000_000_000*1-500_000_000*1-ASq 1-ASp 1
  have hUP_size (P:K[X]) (hP:P∈T'):K7<(U_P P).card:=by
   have K3:P∈T:=(Finset.mem_sdiff.mp hP).1
   have O2:P ∉ L6:=(Finset.mem_sdiff.mp hP).2
   have S0:(B P ∩ ByY).card≤3804:=by
    by_contra hgt;push Not at hgt;exact O2 (Finset.mem_filter.mpr ⟨K3,hgt⟩)
   have P9:B P ⊆ U_P P ∪ (K5 ∪ (B P ∩ ByY)):=by
    intro z hz
    by_cases h1:z∈K5
    ·exact Finset.mem_union_right _ (Finset.mem_union_left _ h1)
    ·by_cases h2:z∈ByY
     ·exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz,h2⟩))
     ·exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hz,h1⟩,h2⟩)
   have hc:=(Finset.card_le_card P9).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
   have hb:=hBcard P K3
   unfold K7 ASq ASp M at*;omega
  let U:Finset K:=T'.biUnion U_P
  have Kj:U ⊆ Sz \ E_ret:=by
   intro z hz;obtain ⟨P,hP,hzU⟩:=Finset.mem_biUnion.mp hz
   have K3:P∈T:=(Finset.mem_sdiff.mp hP).1
   have K9:z∈B P:=(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzU).1).1
   have K4:z ∉ K5:=(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzU).1).2
   exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨P,K3,K9⟩,fun h=>K4 (Finset.mem_union_left _ h)⟩
  have hU_not_ED (z:K) (hz:z∈U):z ∉ ED:=by
   obtain ⟨P,_,hzU⟩:=Finset.mem_biUnion.mp hz
   have K4:z ∉ K5:=(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzU).1).2
   exact fun h=>K4 (Finset.mem_union_right _ (Finset.mem_union_left _ h))
  have hU_not_EJ (z:K) (hz:z∈U):z ∉ EJ:=by
   obtain ⟨P,_,hzU⟩:=Finset.mem_biUnion.mp hz
   have K4:z ∉ K5:=(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzU).1).2
   exact fun h=>K4 (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ h)))
  have hU_not_EM (z:K) (hz:z∈U):z ∉ EM:=by
   obtain ⟨P,_,hzU⟩:=Finset.mem_biUnion.mp hz
   have K4:z ∉ K5:=(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzU).1).2
   exact fun h=>K4 (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ h))))
  have hU_not_EO (z:K) (hz:z∈U):z ∉ EO:=by
   obtain ⟨P,_,hzU⟩:=Finset.mem_biUnion.mp hz
   have K4:z ∉ K5:=(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzU).1).2
   exact fun h=>K4 (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ h)))))
  have hU_not_E0 (z:K) (hz:z∈U):z ∉ AS6:=by
   obtain ⟨P,_,hzU⟩:=Finset.mem_biUnion.mp hz
   have K4:z ∉ K5:=(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzU).1).2
   exact fun h=>K4 (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ h)))))
  have hU_not_E1 (z:K) (hz:z∈U):z ∉ ByY:=by
   obtain ⟨P,_,hzU⟩:=Finset.mem_biUnion.mp hz;exact (Finset.mem_sdiff.mp hzU).2
  have Pn:AFe u (fun _=>0) 1 U K2 Az K7:=by
   by_contra no
   refine absurd ?_ (not_lt_of_ge HXB)
   have cover:T' ⊆ U.image K2:=by
    intro P hP
    obtain ⟨z,hz⟩:=Finset.card_pos.mp (Nat.zero_le K7 |>.trans_lt (hUP_size P hP))
    exact Finset.mem_image.mpr ⟨z,Finset.mem_biUnion.mpr ⟨P,hP,hz⟩,
     hBconst P (Finset.mem_sdiff.mp hP).1 z (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).1⟩
   have width:21000000000<U.card:=by
    have i:=(Finset.card_le_card cover).trans Finset.card_image_le
    omega
   apply (Finset.card_le_card cover).trans_lt
   apply ucD.uc3.SkV f U K2 Az lo (by intro z y;rw[lift,umT,umT]) width
    (fun z hz=>lowGap z (Kj hz))
   intro z2 hz2U
   have K8:z2∈Sz \ E_ret:=Kj hz2U
   have PR:z2∈Sz:=(Finset.mem_sdiff.mp K8).1
   let r:=D z2 K8
   have F8n:=MrQ Wv r (hlowfit z2 PR) (lowGap z2 K8) (dense z2 K8)
   have dt:3*r.D.Mg-8*wY+1<2*(∑ i:I,Mt.CWu (r.D.k i)):=by
    rw[r.weight,r.orders];exact CiX.oA
   have ft:2*r.D.Mg-6*wY+2<∑ i∈r.D.Az,2*r.D.k i:=
    IBX r.D (r.weight.symm ▸ Wv.upper)
     (by rw[r.weight,r.orders,r.ARs];exact lowGap z2 K8)
   have N8:¬GSJ r.D:=fun hEsc=>
    hU_not_E1 z2 hz2U (Finset.mem_filter.mpr ⟨K8,hEsc_van z2 K8 (hU_not_E0 z2 hz2U) hEsc⟩)
   obtain ⟨s⟩:=(MsA r.D dt ft).resolve_left N8
   have Kw (i:I):f.k i≤3:=r.orders ▸ F8n.Ajd i
   have cs:=ucg.ueQ r Kw
   have Ibi:r.D.Mg+1-5*wY+2*(r.D.n0+r.D.n1)<531403:=by
    rw[r.weight,cs.1,cs.2.1];have pl:=CiX.Sk;norm_num[wY];omega
   refine ⟨r,s,F8n.Ajd,Or.resolve_left ?_ no⟩
   exact core.1 (Or.inl rfl) f Wv CiX CiD Sk
     U K2 Az (fun z hz=>hsupply z (Kj hz))
     (fun z hz=>lowGap z (Kj hz))
     (fun Yw z hz=>Frx Yw _ (hmemS z (Finset.mem_sdiff.mp (Kj hz)).1))
     (fun z hz=>dense z (Kj hz))
     z2 hz2U r F8n s
     (fun bn=>ubQ.GAH bn Ibi)
     den red (fun z hz d=>stays z (hU_not_ED z hz) (K2 z) (Az z) d)
     (cleanJet z2 (hU_not_EJ z2 hz2U)) (cleanMid z2 (hU_not_EM z2 hz2U))
     (cleanOut U hU_not_EO)
  have P7:K7<Fintype.card K:=by
   rw[BF64.card_ext3];unfold K7 ASq ASp;norm_num
  have hbound:=M4m P7 T' U_P hUP_size K2
   (fun P hP z hz=>hBconst P (Finset.mem_sdiff.mp hP).1 z
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).1) Az Pn
  unfold K7 ASq ASp at hbound
  omega
end ProximityPrize.SubmissionBinaryLower.uACx
end
namespace ProximityPrize.SubmissionBinaryLower.uACx
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq ukp ucZ ucK
open ubx (A Tg udz uhQ)
open udD (VJ AtI umT G1i G1j
 uz7 u9I)
open uu6 (AGy)
open BCHKSSubstitutionVanish
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
theorem G08 {g:Nd K} (hg:g≠0) (T:Finset (Polynomial K))
  (hT:∀ P∈T,g.eval P=0):T.card≤g.natDegree:=by
 have AQ2:T ⊆ g.roots.toFinset:=fun P hP=>
  Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg).mpr (hT P hP))
 exact (Finset.card_le_card AQ2).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' g))
private lemma Lo {R:Type*} [Semiring R] {ι:Type*} (s:Finset ι)
  (f:ι→Polynomial R) (n:ℕ):
  (∑ i∈s,f i).coeff n=∑ i∈s,(f i).coeff n:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp
 | insert a s ha ih=>rw[Finset.sum_insert ha,Polynomial.coeff_add,ih,Finset.sum_insert ha]
theorem STr {F0:Wa K}
  (ADE:Irreducible F0) (hD:ADM F0=0) (AOH:F0.natDegree=2) (hf1:F0.coeff 1=0):
  False:=by
 classical
 have ⟨GcK,_,_,_,hf0_d,_⟩:=utP.IB5 hD (le_of_eq AOH)
 have IiR:∀ j,j % 2=1→(F0.coeff 0).coeff j=0:=
  (utP.u1w (F0.coeff 0)).mp (by rw[hf0_d,hf1,udD.FEe])
 have IiT:∀ j,j % 2=1→(F0.coeff 2).coeff j=0:=
  (utP.u1w (F0.coeff 2)).mp GcK
 have GcB:∀ k j i,i % 2=1→(((F0.coeff k).coeff j).coeff i)=0:=by
  intro k j i hi
  rcases (show k=0∨k=1∨k=2∨3≤k by omega) with rfl | rfl | rfl | hk3
  ·have h0:=congrArg (fun Q:Wa K=>((Q.coeff 0).coeff j).coeff (i-1)) hD
   rw[uhv,Polynomial.coeff_zero,Polynomial.coeff_zero,Polynomial.coeff_zero] at h0
   simp only[↓reduceIte,add_zero,ATa,Polynomial.coeff_derivative] at h0
   have hi1:i-1+1=i:=by omega
   have BHC:((i-1:ℕ):K)+1=1:=by
    have h2:(2:K)=0:=CharTwo.two_eq_zero
    have:((i-1:ℕ):K)=0:=by
     rw[show i-1=2*((i-1)/2) by omega];push_cast;rw[h2,zero_mul]
    rw[this,zero_add]
   rw[hi1,BHC,mul_one] at h0;exact h0
  ·rw[hf1];simp
  ·have h2d:=congrArg (fun Q:Wa K=>((Q.coeff 2).coeff j).coeff (i-1)) hD
   simp only[uhv,show (2:ℕ)≠0 by decide,↓reduceIte,show (2:ℕ)-1=1 by rfl,
    hf1,Polynomial.derivative_zero,add_zero,Polynomial.coeff_zero,ATa,
    Polynomial.coeff_derivative] at h2d
   have hi1:i-1+1=i:=by omega
   have BHC:((i-1:ℕ):K)+1=1:=by
    have h2:(2:K)=0:=CharTwo.two_eq_zero
    have:((i-1:ℕ):K)=0:=by
     rw[show i-1=2*((i-1)/2) by omega];push_cast;rw[h2,zero_mul]
    rw[this,zero_add]
   rw[hi1,BHC,mul_one] at h2d;exact h2d
  ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (p:=F0) (by omega),Polynomial.coeff_zero,Polynomial.coeff_zero]
 have GcC:∀ k j,j % 2=1→(F0.coeff k).coeff j=0:=by
  intro k j hj
  rcases (show k=0∨k=1∨k=2∨3≤k by omega) with rfl | rfl | rfl | hk3
  ·exact IiR j hj
  ·rw[hf1];simp
  ·exact IiT j hj
  ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (p:=F0) (by omega),Polynomial.coeff_zero]
 have GS2:Function.Surjective (frobenius K 2):=
  Finite.surjective_of_injective (frobenius_inj K 2)
 let Cyl (a:K):K:=Classical.choose (GS2 a)
 have Fo5:∀ a:K,(Cyl a)^2=a:=fun a=>Classical.choose_spec (GS2 a)
 let mkBi (g:Nd K):Nd K:=
  ∑ j∈Finset.range (g.natDegree/2+1),Polynomial.monomial j
   (∑ i∈Finset.range ((g.coeff (2*j)).natDegree/2+1),
    Polynomial.monomial i (Cyl ((g.coeff (2*j)).coeff (2*i))))
 have Ls:∀ g:Nd K,
   (∀ j,j % 2=1→g.coeff j=0)→(∀ j i,i % 2=1→(g.coeff j).coeff i=0)→
   (mkBi g)^2=g:=by
  intro g hgY hgX
  dsimp only[mkBi]
  rw[sum_pow_char 2]
  apply Polynomial.ext;intro j;apply Polynomial.ext;intro i
  rw[Lo,Lo]
  by_cases hj:j % 2=0
  ·by_cases hj_le:j/2<g.natDegree/2+1
   ·rw[Finset.sum_eq_single (j/2)]
    ·rw[sq,Polynomial.monomial_mul_monomial,← sq,sum_pow_char 2,show j/2+j/2=j by omega,
      Polynomial.coeff_monomial_same,Lo,show 2*(j/2)=j by omega]
     by_cases hi:i % 2=0
     ·by_cases hi_le:i/2<(g.coeff j).natDegree/2+1
      ·rw[Finset.sum_eq_single (i/2)]
       ·rw[sq,Polynomial.monomial_mul_monomial,← sq,Fo5,show i/2+i/2=i by omega,
         show 2*(i/2)=i by omega,Polynomial.coeff_monomial_same]
       ·intro i' _ UA
        rw[sq,Polynomial.monomial_mul_monomial]
        simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show i'+i'≠i by omega)]
       ·intro h;exact absurd (Finset.mem_range.mpr hi_le) h
      ·rw[Finset.sum_eq_zero]
       ·symm;exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
       ·intro i' hi';rw[sq,Polynomial.monomial_mul_monomial]
        simp only[Polynomial.coeff_monomial,Finsupp.single_apply,
         if_neg (show i'+i'≠i by have:=Finset.mem_range.mp hi';omega)]
     ·rw[Finset.sum_eq_zero,hgX j i (by omega)]
      intro i' _;rw[sq,Polynomial.monomial_mul_monomial]
      simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show i'+i'≠i by omega)]
    ·intro j' _ UA
     rw[sq,Polynomial.monomial_mul_monomial]
     simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show j'+j'≠j by omega),Polynomial.coeff_zero]
    ·intro h;exact absurd (Finset.mem_range.mpr hj_le) h
   ·rw[Finset.sum_eq_zero]
    ·symm;rw[Polynomial.coeff_eq_zero_of_natDegree_lt (p:=g) (by omega),Polynomial.coeff_zero]
    ·intro j' hj';rw[sq,Polynomial.monomial_mul_monomial]
     simp only[Polynomial.coeff_monomial,Finsupp.single_apply,
      if_neg (show j'+j'≠j by have:=Finset.mem_range.mp hj';omega),Polynomial.coeff_zero]
  ·rw[Finset.sum_eq_zero,hgY j (by omega),Polynomial.coeff_zero]
   intro j' _;rw[sq,Polynomial.monomial_mul_monomial]
   simp only[Polynomial.coeff_monomial,Finsupp.single_apply,if_neg (show j'+j'≠j by omega),Polynomial.coeff_zero]
 let H0:Wa K:=Polynomial.C (mkBi (F0.coeff 0))+Polynomial.C (mkBi (F0.coeff 2))*Polynomial.X
 have LP:H0^2=F0:=by
  have h2C:(2:Wa K)=0:=CharTwo.two_eq_zero
  have hsq:H0^2=Polynomial.C ((mkBi (F0.coeff 0))^2)+Polynomial.C ((mkBi (F0.coeff 2))^2)*Polynomial.X^2:=by
   dsimp only[H0];rw[map_pow,map_pow]
   linear_combination (Polynomial.C (mkBi (F0.coeff 0))*Polynomial.C (mkBi (F0.coeff 2))*Polynomial.X)*h2C
  rw[hsq,Ls (F0.coeff 0) (GcC 0) (GcB 0),Ls (F0.coeff 2) (GcC 2) (GcB 2)]
  apply Polynomial.ext;intro k
  rcases (show k=0∨k=1∨k=2∨3≤k by omega) with rfl | rfl | rfl | hk3
  ·simp[Polynomial.coeff_C_mul_X_pow]
  ·simp[hf1,Polynomial.coeff_C_mul_X_pow]
  ·simp[Polynomial.coeff_C_mul_X_pow]
  ·rw[Polynomial.coeff_add,Polynomial.coeff_C,if_neg (by omega),zero_add,
    Polynomial.coeff_C_mul_X_pow,if_neg (by omega),Polynomial.coeff_eq_zero_of_natDegree_lt (p:=F0) (by omega)]
 have Rv:H0.natDegree=1:=by
  have M5:H0≠0:=fun h0=>ADE.ne_zero (by rw[← LP,h0,zero_pow (by norm_num)])
  have h1:=Polynomial.natDegree_mul M5 M5
  rw[← sq,LP,AOH] at h1;omega
 rcases ADE.isUnit_or_isUnit (by rw[← LP,sq]:F0=H0*H0) with hu | hu<;>
  exact absurd (Polynomial.natDegree_eq_zero_of_isUnit hu) (by omega)
private theorem MT {W s:ℕ} (hW:W≤20693413)
  (AFP:Wa K) (hD:ADM AFP=0) (AOH:AFP.natDegree≤s) (hw:AAE wY AFP≤W):
  wYZ 1 (AtI AFP)≤194:=by
 obtain ⟨WZ,hF0_eq,_⟩:=
  (upr (wY:=wY) (W:=W) (s:=s) (by decide) AFP).mp ⟨hD,AOH,hw⟩
 let fc:UK wY W s→K[X]:=fun e=>Polynomial.C (WZ e)
 have hF:AtI AFP=∑ e,cC (fc e)*ucS e.1:=by
  rw[← uz7,← hF0_eq]
 rw[hF]
 apply u9H (by decide:0<wY) fc
 intro e _
 have ABY:=unw.u7P wY W s (by decide) e
 unfold uck.ABY at ABY
 have vK:W/(wY-1)≤194:=(Nat.div_le_div_right hW).trans (by decide:20693413/(wY-1)≤194)
 simp only[fc,Polynomial.natDegree_C,zero_add,one_mul]
 clear * - ABY vK
 omega
theorem Rrv (u:I→K) (AFP:Wa K)
  (ADE:Irreducible AFP) (hD:ADM AFP=0)
  (AOH:AFP.natDegree=3) (hW:AAE wY AFP≤20693413)
  (T:Finset (K[X]))
  (hT:∀ P∈T,P.natDegree≤wY∧A≤(AGy u P).card∧ABm AFP P=0):
  T.card≤50_000_000_016:=by
 classical
 let W:=AAE wY AFP
 have Ety:3*(wY-1)≤W:=by
  have nz:AFP.coeff 3≠0:=by
   rw[←AOH,Polynomial.coeff_natDegree]
   exact Polynomial.leadingCoeff_ne_zero.mpr ADE.ne_zero
  have wt:=ukB.u3Q (W:=W) (le_refl (AAE wY AFP)) 3 nz
  omega
 have Po:upb.polar AFP≠0:=upb.HUs AFP ADE AOH ADE.prime
 let KG:=T.filter fun P=>(upb.polar AFP).eval P=0
 let clean:=T.filter fun P=>(upb.polar AFP).eval P≠0
 have Ar4:KG.card≤38:=
  (G08 Po KG (fun P hP=>(Finset.mem_filter.mp hP).2)).trans
    (upb.LTB (B:=19) AFP hW (by decide))
 have Fox:clean.card≤49_999_999_950:=by
   obtain ⟨WZ,hF0_eq,_⟩:=
    (upr (wY:=wY) (W:=W) (s:=3) (by decide) AFP).mp ⟨hD,AOH.le,le_rfl⟩
   let fc:UK wY W 3→K[X]:=fun e=>Polynomial.C (WZ e)
   let F:Wa K[X]:=AtI AFP
   have hF:F=∑ e,cC (fc e)*ucS e.1:=by
    rw[← uz7,← hF0_eq]
   have M9:Irreducible F:=uu5.irreducible AFP ADE
   have hDF:F.natDegree=3:=(G1i AFP).trans AOH
   have hWF:AAE wY F=W:=G1j
   have hZ:wYZ 1 F≤195:=(MT hW AFP hD AOH.le le_rfl).trans (by decide)
   let L (i:I):=∑ e,YS (fc e)*
    udF (C (BinaryIRSProfile.domain i)) (Tg u (fun _=>0) 1 i) e.1
   have hL (i:I):L i≠0:=ukB.u4m _ _ fc (hF ▸ M9.ne_zero)
   let k (i:I):=ukB.C57 (L i)
   have hk (i:I):AHM (L i) (k i)∧∃ p q,p+q=k i∧AVm (L i) p q≠0:=
    ⟨ukB.u5r (hL i),ukB.uyc (hL i)⟩
   obtain ⟨c,hc,hcl,hcu⟩:=up5.MpQ W Ety hW
   obtain ⟨t,ht,hs⟩:=up5.Mx0 c hc k BinaryIRSProfile.card_index
   have ht':=List.all_eq_true.mp hc.1 t ht
   have Lw:=ht'
   unfold up5.Bju.valid at Lw
   obtain ⟨hm_pos,hdeg_t,hH_t,hwidth_t,hcap_t⟩:=of_decide_eq_true Lw
   have hN:Fintype.card I=N:=BinaryIRSProfile.card_index
   obtain ⟨Φ,hΦ,hB,hHZ,Amv⟩:=up5.MwW u (fun _=>0) fc F hF M9 hDF hWF (hZ.trans (by decide)) k hk c t ht'
    hcl hcu Ety hs
   have O0:t.resultantHeight≤up5.EXn:=by
    exact_mod_cast (le_max_left (t.resultantHeight:ℚ) _).trans hcap_t
   have GWY:t.degree c.upper≤49_999_999_950:=by
    rcases Nat.eq_zero_or_pos (t.degree c.upper) with h0 | AGG
    ·omega
    ·have h1:((1048576*t.degree c.upper:ℕ):ℚ)≤(up5.EXn:ℚ):=by
      have hge:=MtU (deg:=t.degree c.upper) (height:=t.resultantHeight) AGG
      have heq:uhQ 1 (t.degree c.upper) t.resultantHeight=
        up5.uhQ 1 (t.degree c.upper) t.resultantHeight:=rfl
      rw[heq] at hge
      exact hge.trans ((le_max_right _ _).trans hcap_t)
     have h2:1048576*t.degree c.upper≤up5.EXn:=by exact_mod_cast h1
     unfold up5.EXn at h2;omega
   have Dbr:(∅:Finset K).card+t.resultantHeight<Fintype.card K:=by
    rw[Finset.card_empty,zero_add,BF64.card_ext3]
    exact O0.trans_lt (by unfold up5.EXn;norm_num)
   have Nr:∀ z ∉ (∅:Finset K),∀ P∈clean,triEval Φ z P=0:=by
    intro z _ P hP
    have K3:=(Finset.mem_filter.mp hP).1
    have hFP:ABm (ZG F z) P=0:=by
     rw[umT];exact (hT P K3).2.2
    refine Amv z P (AGy u P) (hT P K3).1 (hT P K3).2.1 ?_ hFP ?_
    ·intro i hi;simpa using (Finset.mem_filter.mp hi).2
    ·change ((upb.polar F).map (Polynomial.mapRingHom (evalRingHom z))).eval P ≠ 0
     have hz:ZG F z=AFP:=by rw[umT]
     rw [← upb.A3R,hz]
     exact (Finset.mem_filter.mp hP).2
   exact (uzo.count Φ hΦ t.resultantHeight hHZ ∅ Dbr clean Nr).trans (hB.trans GWY)
 have DSx:T ⊆ clean ∪ KG:=by
  intro P hP
  by_cases h0:(upb.polar AFP).eval P=0
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP,h0⟩)
  ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP,h0⟩)
 have Bko:=(Finset.card_le_card DSx).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add Fox Ar4))
 omega
private theorem Q9
  {u:I→K} {AFP:Wa K} (model:up4.Model u (fun _=>0))
  (lift:model.F=AtI AFP) {bound H:ℕ}
  (vK:H<Fintype.card K) (B1K:bound≤99950)
  (equation:∃ R:Nd (Polynomial K),R≠0∧R.natDegree≤bound∧
   (∀ j a,((R.coeff j).coeff a).natDegree≤H)∧
   ∀ (z:K) (P:K[X]) (U:Finset I),P.natDegree≤wY→A≤U.card→
    (∀ i∈U,P.eval (BinaryIRSProfile.domain i)=u i+z*0)→
    ABm (ZG model.F z) P=0→
    triEval (model.F.coeff 1) z P≠0→triEval R z P=0)
  (T:Finset (K[X]))
  (hP:∀ P∈T,P.natDegree≤wY)
  (L8:∀ P∈T,A≤(AGy u P).card)
  (Amv:∀ P∈T,ABm AFP P=0)
  (N2:∀ P∈T,(AFP.coeff 1).eval P≠0):
  T.card≤99950:=by
 obtain ⟨R,ne,rb,Kw,zero⟩:=equation
 have Dbr:(∅:Finset K).card+H<Fintype.card K:=by simpa using vK
 have On:∀ z ∉ (∅:Finset K),∀ P∈T,triEval R z P=0:=by
  intro z _ P K3
  have hv:ABm (ZG model.F z) P=0:=by
   rw[lift,umT];exact Amv P K3
  have hnz:triEval (model.F.coeff 1) z P≠0:=by
   rw[lift]
   have hc:=congrArg (fun q:Wa K=>q.coeff 1) (umT AFP z)
   simp only[ZG,Polynomial.coeff_map,Polynomial.coe_mapRingHom] at hc
   change (((AtI AFP).coeff 1).map (Polynomial.mapRingHom (evalRingHom z))).eval P≠0
   rw[hc]
   exact N2 P K3
  exact zero z P (AGy u P) (hP P K3) (L8 P K3)
   (fun i hi=>by simpa using (Finset.mem_filter.mp hi).2) hv hnz
 exact (uzo.count R ne H Kw ∅ Dbr T On).trans (rb.trans B1K)
private lemma Q8 (x0 y0:K) (e:ℕ × ℕ × ℕ × ℕ):
  (udF x0 y0 e).map (Polynomial.mapRingHom (Polynomial.mapRingHom Polynomial.C))=
   udF (Polynomial.C x0) (Polynomial.C y0) e:=by
 let ψ:AHu K→+*AHu (Polynomial K):=
  Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.C:K→+*Polynomial K)))
 change ψ (udF x0 y0 e)=udF (Polynomial.C x0) (Polynomial.C y0) e
 have hC:∀ a:K,ψ (YS a)=YS (Polynomial.C a):=fun a=>by unfold ψ YS;simp[Polynomial.map_C]
 have hR:ψ Afd=Afd:=by unfold ψ Afd;simp[Polynomial.map_C,Polynomial.map_X]
 have hW:ψ Ahq=Ahq:=by unfold ψ Ahq;simp[Polynomial.map_C,Polynomial.map_X]
 have hT:ψ AkW=AkW:=by unfold ψ AkW;simp[Polynomial.map_X]
 have hU:ψ localU=localU:=by unfold localU;rw[map_add,map_pow,map_mul,map_pow,hW,hT,hR]
 unfold udF
 rw[map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,
  map_add,map_add,map_mul,map_add,map_add,
  hR,hW,hT,hU,hC,hC,hC,hC,map_pow,map_pow]
theorem M08 {Mg d:ℕ} (u:I→K) (fc:UK wY Mg d→K) (i:I) (r:ℕ):
  (AHM (∑ e:UK wY Mg d,YS (fc e)*udF (BinaryIRSProfile.domain i) (u i) e.1) r→
   AHM (∑ e:UK wY Mg d,YS (Polynomial.C (fc e))*
    udF (C (BinaryIRSProfile.domain i)) (C (u i)) e.1) r)∧
  ((∃ p q,p+q=r∧AVm (∑ e:UK wY Mg d,YS (fc e)*
    udF (BinaryIRSProfile.domain i) (u i) e.1) p q≠0)→
   (∃ p q,p+q=r∧AVm (∑ e:UK wY Mg d,YS (Polynomial.C (fc e))*
    udF (C (BinaryIRSProfile.domain i)) (C (u i)) e.1) p q≠0)):=by
 have Mp:
   (∑ e:UK wY Mg d,YS (Polynomial.C (fc e))*
    udF (Polynomial.C (BinaryIRSProfile.domain i)) (Polynomial.C (u i)) e.1)=
   (∑ e:UK wY Mg d,YS (fc e)*udF (BinaryIRSProfile.domain i) (u i) e.1).map
    (Polynomial.mapRingHom (Polynomial.mapRingHom Polynomial.C)):=by
  let ψ:AHu K→+*AHu (Polynomial K):=
   Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.C:K→+*Polynomial K)))
  change _=ψ _
  rw[map_sum]
  apply Finset.sum_congr rfl;intro e _
  rw[map_mul]
  exact congrArg₂ (·*·) (by unfold ψ YS;simp[Polynomial.map_C])
   (Q8 (BinaryIRSProfile.domain i) (u i) e.1).symm
 rw[Mp]
 constructor
 ·intro h p q hpq
  simp only[AVm,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
  change Polynomial.map Polynomial.C (AVm _ p q)=0
  rw[h p q hpq,Polynomial.map_zero]
 ·rintro ⟨p,q,hpq,UA⟩
  refine ⟨p,q,hpq,?_⟩
  simp only[AVm,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
  exact (Polynomial.map_ne_zero_iff Polynomial.C_injective).mpr UA
theorem SfT (u:I→K) (AFP:Wa K)
  (ADE:Irreducible AFP) (hD:ADM AFP=0)
  (AOH:AFP.natDegree=2) (hW:AAE wY AFP≤20693413)
  (T:Finset (K[X]))
  (hT:∀ P∈T,P.natDegree≤wY∧A≤(AGy u P).card∧ABm AFP P=0):
  T.card≤1_500_000_000_050:=by
 classical
 let Mg:=AAE wY AFP
 have ByD:(Mg:ℚ)/(wY:ℚ)≤uxT.CeM:=by
  rw[div_le_iff₀ (by decide:(0:ℚ)<wY)]
  have h:(Mg:ℚ)≤20693413:=by exact_mod_cast hW
  norm_num[wY,uxT.CeM];linarith
 by_cases hf1:AFP.coeff 1=0
 ·exact False.elim (STr ADE hD AOH hf1)
 ·obtain ⟨WZ,hF0_eq,_⟩:=
   (upr (wY:=wY) (W:=Mg) (s:=2) (by norm_num[wY]) AFP).mp ⟨hD,le_of_eq AOH,le_rfl⟩
  have ByE:AFP.coeff 2≠0:=by
   rw[← AOH,Polynomial.coeff_natDegree];exact Polynomial.leadingCoeff_ne_zero.mpr ADE.ne_zero
  have ARc:2*(wY-1)≤Mg:=
   (Nat.le_add_left _ _).trans (ukB.u3Q (le_rfl:AAE wY AFP≤Mg) 2 ByE)
  have Mx:(AFP.coeff 1).natDegree≤25:=by
   have hw1:=ukB.GA4 hW 1
   have h1:=u9I wY (AFP.coeff 1) hf1
   have hle:=h1.trans hw1
   have hw:wY=1048575:=rfl;rw[hw] at hle;omega
  have N0:(AFP.coeff 2).natDegree≤25:=by
   have hw2:=ukB.GA4 hW 2
   have h1:=u9I wY (AFP.coeff 2) ByE
   have hle:=h1.trans hw2
   have hw:wY=1048575:=rfl;rw[hw] at hle;omega
  let L9:=T.filter fun P=>(AFP.coeff 1).eval P=0
  let LI:=T.filter fun P=>(AFP.coeff 2).eval P=0
  let K6:=T.filter fun P=>(AFP.coeff 1).eval P≠0∧(AFP.coeff 2).eval P≠0
  have S5:L9.card≤25:=(G08 hf1 L9 (fun P hP=>(Finset.mem_filter.mp hP).2)).trans Mx
  have SE:LI.card≤25:=(G08 ByE LI (fun P hP=>(Finset.mem_filter.mp hP).2)).trans N0
  have Rd:T.card≤K6.card+50:=by
   have AQ2:T ⊆ K6 ∪ (L9 ∪ LI):=by
    intro P hP;simp only[Finset.mem_union,K6,L9,LI,Finset.mem_filter]
    by_cases h1:(AFP.coeff 1).eval P=0
    ·exact Or.inr (Or.inl ⟨hP,h1⟩)
    ·by_cases h2:(AFP.coeff 2).eval P=0
     ·exact Or.inr (Or.inr ⟨hP,h2⟩)
     ·exact Or.inl ⟨hP,h1,h2⟩
   have hle:=(Finset.card_le_card AQ2).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
   omega
  have EW6:=fun fc i r=>M08 (Mg:=Mg) (d:=2) u fc i r
  have Ep7:(AtI AFP).natDegree=AFP.natDegree:=G1i AFP
  have Fl3:=uzn.u7W (uu5.irreducible AFP ADE) (by rw[Ep7];omega)
  have GS4:AAE wY (AtI AFP)=Mg:=G1j
  have Rh:K6.card≤1_500_000_000_000:=by
   by_cases DeR:K6.Nonempty
   ·obtain ⟨lN,CMe⟩:=DeR
    obtain ⟨hP₀T,hP₀1,hP₀2⟩:=Finset.mem_filter.mp CMe
    let Loc (i:I):AHu K:=
     ∑ e:UK wY Mg 2,YS (WZ e)*udF (BinaryIRSProfile.domain i) (u i) e.1
    have Cxm:∀ i:I,Loc i≠0:=fun i=>
     ukB.u4m (BinaryIRSProfile.domain i) (u i) WZ (hF0_eq ▸ ADE.ne_zero)
    let k:I→ℕ:=fun i=>ukB.C57 (Loc i)
    have Amv:∀ i,AHM (Loc i) (k i):=fun i=>ukB.u5r (Cxm i)
    have FFc:∀ p:Polynomial (RatFunc K),
      p∣(AFP.coeff 0).map (algebraMap (Polynomial K) (RatFunc K))→
      p∣(AFP.coeff 1).map (algebraMap (Polynomial K) (RatFunc K))→
      p∣(AFP.coeff 2).map (algebraMap (Polynomial K) (RatFunc K))→
      IsUnit p:=fun p hp0 hp1 hp2=>
     ukB.G3R ADE (by omega) p fun k'=>by
      rcases (show k'=0∨k'=1∨k'=2∨3≤k' by omega) with rfl | rfl | rfl | hk3
      ·exact hp0
      ·exact hp1
      ·exact hp2
      ·rw[Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),Polynomial.map_zero];exact dvd_zero _
    rcases uAnr.M6B WZ u k Amv lN (hT lN hP₀T).1 (AGy u lN)
      (hT lN hP₀T).2.1 (fun i hi=>(Finset.mem_filter.mp hi).2)
      (by rw[← hF0_eq];exact hf1) (by rw[← hF0_eq];exact ByE)
      (by rw[← hF0_eq];exact hP₀1) (by rw[← hF0_eq];exact hP₀2)
      ByD (by rw[← hF0_eq];exact FFc) with BmN | recovery
    ·obtain ⟨m,s,AIs,AGM,δN,δD,hm,hs,Bu3,hδN,DIi,Av9,A5i,AM9⟩:=BmN
     have FFf:∑ e:UK wY Mg 2,cC (Polynomial.C (WZ e))*ucS e.1=AtI AFP:=by
      rw[← uz7,← hF0_eq]
     have AGG:(0:ℚ)<(δN:ℚ)/(δD:ℚ):=div_pos (by exact_mod_cast hδN) (by exact_mod_cast DIi)
     exact MuK u AM9 (by omega) hs hm Bu3 ARc Av9 WZ
      (by rw[FFf];exact Fl3) (by rw[FFf,Ep7,AOH])
      (by rw[FFf,GS4]) k
      (fun i=>⟨(EW6 WZ i (k i)).1 (Amv i),fun _=>
       (EW6 WZ i (k i)).2 (ukB.uyc (Cxm i))⟩)
      (AGG.trans A5i) K6 (fun P hP=>by
       have K3:=(Finset.mem_filter.mp hP).1
       exact ⟨(hT P K3).1,(hT P K3).2.1,by rw[← hF0_eq];exact (hT P K3).2.2⟩)
    ·let F:=AtI AFP
     let fc (e:UK wY Mg 2):=Polynomial.C (WZ e)
     have eq:F=∑ e,cC (fc e)*ucS e.1:=by
      rw[← uz7,← hF0_eq]
     have inv:ADM F=0:=by
      apply ((upr (wY:=wY) (W:=Mg) (s:=2) (by decide) F).mpr ?_).1
      refine ⟨fc,eq,?_⟩
      intro c hc;funext i
      rw[← uck.EGl (by decide:0<wY) c i,← hc,eq,
       uck.EGl (by decide:0<wY)]
     have sd:F.natDegree=2:=Ep7.trans AOH
     have Re:wYZ 1 F≤194:=MT hW AFP hD AOH.le le_rfl
     have AAq:UT 1 F≤196:=by
      apply (ucK.G1Z 1 F).trans
      rw[sd,one_mul];omega
     have line (i:I):Tg u (fun _=>0) 1 i=Polynomial.C (u i):=by simp[Tg]
     let model:up4.Model u (fun _=>0):={
      WF:=Mg,fc:=fc,F:=F,eq:=eq,weight:=GS4,slope:=sd,invariant:=inv,
      irreducible:=uu5.irreducible AFP ADE,BCh:=Fl3,k:=k,
      ord:=fun i=>by simpa only [line,ucz.localized,fc] using (EW6 WZ i (k i)).1 (Amv i),
      ATb:=fun i=>by simpa only [line,ucz.localized,fc] using
       (EW6 WZ i (k i)).2 (ukB.uyc (Cxm i)),
      lower:=ARc}
     have count:=fun {bound H} vK B1K equation=>
      Q9 model rfl (bound:=bound) (H:=H) vK B1K equation
       K6 (fun P hP=>(hT P (Finset.mem_filter.mp hP).1).1)
       (fun P hP=>(hT P (Finset.mem_filter.mp hP).1).2.1)
       (fun P hP=>(hT P (Finset.mem_filter.mp hP).1).2.2)
       (fun P hP=>(Finset.mem_filter.mp hP).2.1)
     have DES:UT 1 model.F≤197:=AAq.trans (by decide)
     have AYf:K6.card≤99950:=by
      rcases recovery with ⟨d2,dg,d1,ds,mode,l,uq,cover,rr,g,lo,hi,gl,gu,DJo⟩ |
       ⟨lo,hi⟩ | ⟨lo,hi,DJo⟩
      ·obtain ⟨p,ok,X7,rfl,rfl,rfl,rfl,rfl,low,high⟩:=cover _ lo hi
       exact count (by rw[BF64.card_ext3];exact X7.2.2) X7.2.1
        (uje.LIh model DES p ok rr (AGy u lN) g low high gl gu DJo)
      ·exact count (by rw[BF64.card_ext3];decide) (by decide) (uje.win76.OfV model DES lo hi)
      ·rcases le_total ((Mg:ℚ)/wY) (236/100) with Bdl | Bdl
       ·exact count (by rw[BF64.card_ext3];exact uje.uARO.usY.2.2)
         uje.uARO.usY.2.1
         (uje.uARO.uqv model DES (AGy u lN) lo Bdl DJo)
       rcases le_total ((Mg:ℚ)/wY) (245/100) with CEC | CEC
       ·exact count (by rw[BF64.card_ext3];exact uje.uARP.usY.2.2)
         uje.uARP.usY.2.1
         (uje.uARP.uqv model DES (AGy u lN) Bdl CEC DJo)
       rcases le_total ((Mg:ℚ)/wY) (254/100) with Ckg | Ckg
       ·exact count (by rw[BF64.card_ext3];exact uje.uARQ.usY.2.2)
         uje.uARQ.usY.2.1
         (uje.uARQ.uqv model DES (AGy u lN) CEC Ckg DJo)
       rcases le_total ((Mg:ℚ)/wY) (263/100) with cut3 | cut3
       ·exact count (by rw[BF64.card_ext3];exact uje.uARR.usY.2.2)
         uje.uARR.usY.2.1
         (uje.uARR.uqv model DES (AGy u lN) Ckg cut3 DJo)
       rcases le_total ((Mg:ℚ)/wY) (272/100) with cut4 | cut4
       ·exact count (by rw[BF64.card_ext3];exact uje.uARS.usY.2.2)
         uje.uARS.usY.2.1
         (uje.uARS.uqv model DES (AGy u lN) cut3 cut4 DJo)
       rcases le_total ((Mg:ℚ)/wY) (281/100) with cut5 | cut5
       ·exact count (by rw[BF64.card_ext3];exact uje.uART.usY.2.2)
         uje.uART.usY.2.1
         (uje.uART.uqv model DES (AGy u lN) cut4 cut5 DJo)
       ·exact count (by rw[BF64.card_ext3];exact uje.End77.usY.2.2)
         uje.End77.usY.2.1
         (uje.End77.uqv model DES (AGy u lN) cut5 hi DJo)
     exact AYf.trans (by decide)
   ·rw[Finset.not_nonempty_iff_eq_empty.mp DeR,Finset.card_empty];omega
  omega
