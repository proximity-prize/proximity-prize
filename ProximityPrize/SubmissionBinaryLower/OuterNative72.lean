import ProximityPrize.SubmissionBinaryLower.OuterStable72
import ProximityPrize.SubmissionBinaryLower.OuterSpots72
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleHybridProfile6407
import ProximityPrize.SubmissionBinaryLower.GateShort41
import Mathlib.FieldTheory.IsAlgClosed.Basic
set_option Elab.async false
set_option linter.all false
section ProofsOuterNative72
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.uiU
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary ubY
open ubi ubw ucZ ucK ucb
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L
local notation "I" => BinaryIRSProfile.Index
local notation (priority:=high) "X" => Polynomial.X
variable {u₀ u₁:I-> K} {q:ℕ} {f:Model u₀ u₁ q} {z:K} {p:K[X]} {a:Finset I}
lemma bottom (d:NativeAt f z p a):d.D.gj 0=atSeed (cf f.F 1 0) z:=by
 have b:d.D.f1.coeff 0=d.D.gj 0:=by simpa using d.D.ukh 0
 have c:d.D.f1=(ubu f.F z).coeff 1:=by
  rw[<-d.contact];unfold ubY.ubN.f1
  rfl
 rw[<-b,c];simp only[atSeed,cf,ubu,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
lemma spot_max (d:NativeAt f z p a) {h:K[X][X]}(c:Clear BinaryIRSProfile.domain f.F h z)(k:Caught BinaryIRSProfile.domain f.F h z):
  (spots d.D).card<=h.natDegree:=by
 let r:=(atSeed h z).map jK;have b:Function.Injective jK:=(algebraMap K L).injective;have m:r≠0:=(Polynomial.map_ne_zero_iff b).mpr c.hn;have rd:r.natDegree=h.natDegree:=(natDegree_map_eq_of_injective b _).trans c.degree
 have j:spots d.D⊆r.roots.toFinset:=by
  intro x hx;obtain ⟨e,hx,hl,hb,hc⟩:=Finset.mem_filter.mp hx
  have ha:((d.D.gj 2).map jK).eval x=0:=((mem_roots
    (by intro z;rw[z,map_zero,eval_zero] at hl;exact hl rfl)).mp (Multiset.mem_toFinset.mp e))
  refine Multiset.mem_toFinset.mpr ((mem_roots m).mpr ?_);let l:K[X]→+*L:=(evalRingHom x).comp (mapRingHom jK)
  have g:l (nodes BinaryIRSProfile.domain)≠0:=by
   unfold nodes;rw[map_prod]
   apply Finset.prod_ne_zero_iff.mpr;intro i _;change ((X-C (BinaryIRSProfile.domain i)).map jK).eval x≠0;rw[Polynomial.map_sub,map_X,map_C,eval_sub,eval_X,eval_C];exact sub_ne_zero.mpr fun he=>hx ⟨i,he⟩
  have h2:d.D.gj 2=atSeed (cf f.F 1 4) z:=d.leading_specialization;have h1:d.D.gj 1=atSeed (cf f.F 1 2) z:=d.middle_specialization;rw[h2] at ha hl;rw[h1] at hb;rw[bottom d] at hc;apply k l g _ ha hb hc;rw[<-(shape f.slope f.invariant).1];unfold atSeed at hl ⊢;rw[derivative_map,derivative_map] at hl;exact hl
 exact (Finset.card_le_card j).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans rd.le))
private lemma eval_nonzero_of_coprime_map {k l:Type*} [Field k] [Field l](j:k →+* l) {r a:k[X]}(c:IsCoprime r a)(x:l)(d : (r.map j).eval x = 0) : (a.map j).eval x ≠ 0:=by have b:=c.map ((evalRingHom x).comp (mapRingHom j));change IsCoprime ((r.map j).eval x) ((a.map j).eval x) at b;intro ha;rw[d,ha] at b;exact not_isCoprime_zero_zero b
private lemma simple_divisor_root_card {l:Type*} [Field l] [IsAlgClosed l]
    {r g:l[X]}(f:g ≠ 0)(e:r ∣ g)(d : ∀ x ∈ r.roots,g.derivative.eval x ≠ 0) :
    r.roots.toFinset.card = r.natDegree:=by
  have i:r.roots.Nodup:=by
    rw[Multiset.nodup_iff_count_le_one];intro x
    by_cases c:x ∈ r.roots
    .rw[count_roots]
     have b:=d x c;have a:g.derivative ≠ 0:=fun hz=>b (by rw[hz,eval_zero])
     have h:g.derivative.rootMultiplicity x = 0:=by
       by_contra! h
       exact b ((rootMultiplicity_pos a).mp (by omega))
     have k:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero g x a;have j:=rootMultiplicity_le_rootMultiplicity_of_dvd f e x;omega
    .rw[Multiset.count_eq_zero.mpr c]
     exact Nat.zero_le 1
  rw[Multiset.toFinset_card_of_nodup i,IsAlgClosed.card_roots_eq_natDegree]

private lemma native_spot_subset {k l i:Type*} [Field k] [Field l](j:k →+* l)(f:i → k) {r g a b c:k[X]}(s:r ≠ 0)(q : (g.map j) ≠ 0)(n:Function.Injective j)(p:r ∣ g)(o:r ∣ a)(db:r ∣ b)(h : (g.map j).derivative = c.map j)(m:IsCoprime r c)(grid : ∀ i,IsCoprime r (Polynomial.X-Polynomial.C (f i))) :
    ((r.map j).roots.toFinset:Finset l) ⊆
      (g.map j).roots.toFinset.filter fun x =>
        (¬ ∃ i,x=j (f i)) ∧ ((g.map j).derivative.eval x ≠ 0) ∧
        (a.map j).eval x=0 ∧ (b.map j).eval x=0:=by
  intro x hx
  have e : (r.map j).eval x = 0 :=
    (mem_roots ((Polynomial.map_ne_zero_iff n).mpr s)).mp (Multiset.mem_toFinset.mp hx)
  have d {v:k[X]} (dv:r ∣ v) : (v.map j).eval x = 0:=by
    obtain ⟨w,rfl⟩:=dv;rw[Polynomial.map_mul,eval_mul,e,zero_mul]
  refine Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots q).mpr (d p)),?_,?_,d o,d db⟩
  .rintro ⟨ii,rfl⟩
   exact (eval_nonzero_of_coprime_map j (grid ii) _ e) (by simp)
  .rw[h]
   exact eval_nonzero_of_coprime_map j m x e

private lemma specDivides {h:K[X][X]}(a:Gate f.F h (mixed q f.F))(i:ℕ) :
    atSeed h z ∣ atSeed (cf f.F 1 i) z:=by rcases a.all i with ⟨v,hv⟩;refine ⟨atSeed v z,?_⟩;unfold atSeed;rw[hv,Polynomial.map_mul]
private lemma specDerivative (d:NativeAt f z p a) :
    ((d.D.gj 2).map jK).derivative = (atSeed (head f.F) z).map jK:=by rw[d.leading_specialization,derivative_map];unfold atSeed;rw[derivative_map];have b:=(shape f.slope f.invariant).1;unfold cf at b;rw[b]
private lemma nativeSpotRoots (d:NativeAt f z p a) {h:K[X][X]}(e:Gate f.F h (mixed q f.F))(c:Clear BinaryIRSProfile.domain f.F h z) :
    ((atSeed h z).map jK).roots.toFinset ⊆ spots d.D:=by
  have j:Function.Injective jK:=(algebraMap K L).injective;have w : (d.D.gj 2).map jK ≠ 0:=(Polynomial.map_ne_zero_iff j).mpr d.D.ucc;have t:atSeed h z ∣ d.D.gj 2:=by rw[d.leading_specialization];exact specDivides e 4
  have ga:atSeed h z ∣ d.D.gj 1:=by rw[d.middle_specialization];exact specDivides e 2
  have s:atSeed h z ∣ d.D.gj 0:=by rw[bottom d];exact specDivides e 0
  intro x hx;have o : ((atSeed h z).map jK) ≠ 0:=(Polynomial.map_ne_zero_iff j).mpr c.hn
  have root : ((atSeed h z).map jK).eval x=0 :=
    (mem_roots o).mp (Multiset.mem_toFinset.mp hx)
  have b (g:K[X]) (hdiv:atSeed h z ∣ g) : (g.map jK).eval x = 0:=by
    obtain ⟨v,hv⟩:=hdiv;rw[hv,Polynomial.map_mul,eval_mul,root,zero_mul]
  have m : ((d.D.gj 2).map jK).eval x=0:=b (d.D.gj 2) t
  have r:x ∈ ((d.D.gj 2).map jK).roots.toFinset :=
    Multiset.mem_toFinset.mpr ((mem_roots w).mpr m)
  have y : ¬ ∃ i:I,x=jK (BinaryIRSProfile.domain i):=by
    rintro ⟨i,eq⟩
    have nc : ((Polynomial.X-Polynomial.C (BinaryIRSProfile.domain i)).map jK).eval x ≠ 0 :=
      eval_nonzero_of_coprime_map (k:=K) (l:=L) jK (c.grid i) x root
    apply nc;rw[eq,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,eval_sub,eval_X,eval_C,sub_self]
  have hd : ((atSeed (head f.F) z).map jK).eval x ≠ 0 :=
    eval_nonzero_of_coprime_map (k:=K) (l:=L) jK c.lead x root
  have n : ((d.D.gj 2).map jK).derivative.eval x ≠ 0:=by
    rw[specDerivative d];exact hd
  unfold spots;exact Finset.mem_filter.mpr ⟨r,y,n,b (d.D.gj 1) ga,b (d.D.gj 0) s⟩

private lemma nativeRootCard (d:NativeAt f z p a) {h:K[X][X]}(g:Gate f.F h (mixed q f.F))(b:Clear BinaryIRSProfile.domain f.F h z) :
    ((atSeed h z).map jK).roots.toFinset.card = h.natDegree:=by
  have c:Function.Injective jK:=(algebraMap K L).injective;have n : (d.D.gj 2).map jK ≠ 0:=(Polynomial.map_ne_zero_iff c).mpr d.D.ucc
  have m : ((atSeed h z).map jK) ∣ ((d.D.gj 2).map jK):=by
    have i:atSeed h z ∣ d.D.gj 2:=by
      rw[d.leading_specialization];exact specDivides g 4
    obtain ⟨j,hj⟩:=i;exact ⟨j.map jK,by rw[hj,Polynomial.map_mul]⟩
  have o : ((atSeed h z).map jK) ≠ 0:=(Polynomial.map_ne_zero_iff c).mpr b.hn
  have e (x:L) (hx:x ∈ ((atSeed h z).map jK).roots) :
      ((d.D.gj 2).map jK).derivative.eval x ≠ 0:=by
    have root : ((atSeed h z).map jK).eval x = 0:=(mem_roots o).mp hx
    have r : ((atSeed (head f.F) z).map jK).eval x ≠ 0 :=
      eval_nonzero_of_coprime_map (k:=K) (l:=L) jK b.lead x root
    rw[specDerivative d];exact r
  have card : ((atSeed h z).map jK).roots.toFinset.card = ((atSeed h z).map jK).natDegree :=
    simple_divisor_root_card n m e
  rw[natDegree_map_eq_of_injective c] at card;exact card.trans b.degree

lemma spot_eq_degree (d:NativeAt f z p a) {h:K[X][X]}(c:Gate f.F h (mixed q f.F))(b:Clear BinaryIRSProfile.domain f.F h z)(g:Caught BinaryIRSProfile.domain f.F h z) :
    (spots d.D).card = h.natDegree:=by have i : (spots d.D).card ≤ h.natDegree:=spot_max d b g;have e:=Finset.card_le_card (nativeSpotRoots d c b);rw[nativeRootCard d c b] at e;exact le_antisymm i e
def Ready (f:Model u₀ u₁ q)(S:Finset K):Prop:=
 ∃ h:K[X][X],Gate f.F h (mixed q f.F) /\ h.natDegree<=428636 /\
   ∀z∈S,Clear BinaryIRSProfile.domain f.F h z /\ Caught BinaryIRSProfile.domain f.F h z
lemma ready (f:Model u₀ u₁ q)(fw:f.WF<=5671510)(a:mixed q f.F<=42*q):
 ∃ E:Finset K,E.card<=470000000*q/\∀ S:Finset K,(∀z∈S,z∉E)->Ready f S:=by
 obtain ⟨h,E,g,d,ec,t⟩:=stable BinaryIRSProfile.domain BinaryIRSProfile.card_index f.irreducible.ne_zero f.slope f.invariant f.quartic
  (f.fw.le.trans fw) a
 exact ⟨E,ec,fun S hz=>⟨h,g,d,fun z e=>t z (hz z e)⟩⟩
end ProximityPrize.SubmissionBinaryLower.uiU
end ProofsOuterNative72
section ProofsGateWr72
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower.ueX
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY N)
open ubi ubw ucq ucZ
open udD (G_val)
open ucK uck ucz udC ueS
open udH uda udR
open ucF (cut)
open udj (regular three interpolate uxF)
open ucg (count)
open ubx (linePow udz)
open udo (CapWitness)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
private lemma uAE9 {R:Type} [Fintype R](m s b J T:ℕ)(e:2*m<=J+s)(d:b<=m)(n:ℕ)(g:R->ℕ)(a:Fintype.card R=n)(c: ∀j,g j=m):
  (∑j,Fintype.card (ubo.Tests (g j) s b J T)) =
  n*(feeRows m s b J*(T+1)):=by
 simp only[c,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,a,
  ubo.card_tests m s b J T e d]
 rfl
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
attribute [local irreducible] rankKerD localMoment
namespace Wr72
private lemma uow:
  affineMoments 1048575 4023 22894 4024 =
   ![8098300,21719640600,0,0x50e96f0b9ce0dc,0x3b9b7826761a4712a,0,0,0]:=
 uel' (by decide +kernel)
private lemma uox:
  affineMoments 1048575 4023 22894 22894 =
   ![84021745,1043535329850,0,0xf2f77be9715fdef,0x39180b41038cccaa1b4,0,0,0]:=udB_m uow (by decide +kernel)
private lemma uoy:
  moments 1048575 4023 22894 =
   (84021745,1043535329850,0xf2f77be9715fdef,0x39180b41038cccaa1b4):=by
 rw[uj1,uox];rfl
private lemma uot:
  affineMoments 1048575 4022 22889 4023 =
   ![8094276,21703452048,0,0x50d9fec48f67a8,0x3b8c4e4facce8c0fe,0,0,0]:=
 uel' (by decide +kernel)
private lemma uou:
  affineMoments 1048575 4022 22889 22889 =
   ![83982761,1042820966682,0,0xf2cce79b699b25a,0x390ad74cb729d4f5ee7,0,0,0]:=udB_m uot (by decide +kernel)
private lemma uov:
  moments 1048575 4022 22889 =
   (83982761,1042820966682,0xf2cce79b699b25a,0x390ad74cb729d4f5ee7):=by
 rw[uj1,uou];rfl
private lemma uym:
  rankKerD 7662 4023=185068784103/\localMoment 7662 4023=0x4535028be72c4:=
 ubt.ubs' (by decide +kernel)
private lemma uyn:
  rankKerD 7662 4022=185032804170/\localMoment 7662 4022=0x45307ced78e8b:=
 ubt.ubs' (by decide +kernel)
private lemma uyo:
  rankKerD 7661 4022=184979253633/\localMoment 7661 4022=0x45299db40be60:=
 ubt.ubs' (by decide +kernel)
private lemma uyp:
  rankKerD 7660 4022=184925711141/\localMoment 7660 4022=0x4522bef02d007:=
 ubt.ubs' (by decide +kernel)
private lemma uyq:
  rankKerD 8103 4023=209473823328/\localMoment 8103 4023=0x51be8963cb906:=
 ubt.ubs' (by decide +kernel)
private lemma uyr:
  rankKerD 8101 4022=209318476013/\localMoment 8101 4022=0x51a9d8e59ac48:=
 ubt.ubs' (by decide +kernel)
private lemma uyk:
  rankKerD 9435 4023=292689045474/\localMoment 9435 4023=0x80af9a37a366e:=
 ubt.ubs' (by decide +kernel)
private lemma uyl:
  rankKerD 9432 4022=292426464735/\localMoment 9432 4022=0x80880a85749ef:=
 ubt.ubs' (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,1223,10557063168,252,121,427964,12565828397,(if q=1 then 23120794413 else 39959802489),0,0⟩
lemma priced (q:ℕ)(a:q=1\/q=2):
  uhe.allowance 7662 38985 41568495533 335115900 q (451091184*q)
   (0x52619e72dbac8000*q) (priceWitness q)=true:=by
 rcases a with rfl | rfl<;>decide +kernel
noncomputable def ufJ {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q):ℕ:=
 15324*A6430+882*(regular f).card+0*235680+3546*(three f).card -
  0*(f.WF-5242874)-1
noncomputable def ucC {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 if f.k i=0 then 7662
 else if f.k i=1 then 7662
 else if f.k i=2 then (if i∈regular f then 8103 else 7662)
 else 9435
noncomputable def ufg {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(i:I):ℕ:=
 if i∈regular f then 441 else 0
def uc6 (q T H m k:ℕ):ℤ:=
 (rankKerD m 4023:ℤ)*(T+1)-q*localMoment m 4023 -
  ((rankKerD (m-k) 4022:ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) 4022)
def uhE (q T H:ℕ)(n₀ n₁ n₃ a b:ℕ):ℤ:=
 (n₀:ℤ)*uc6 q T H 7662 0 +
 (n₁:ℤ)*uc6 q T H 7662 1 +
 (b:ℤ)*uc6 q T H 7662 2 +
 (a:ℤ)*uc6 q T H 8103 2 +
 (n₃:ℤ)*uc6 q T H 9435 3
def ueB (q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ a b:ℕ):ℤ:=
 let T:=450922218*q
 ((W+1)*(((T:ℤ)+1)*84021745-q*1043535329850) -
  (((T:ℤ)+1)*0xf2f77be9715fdef-q*0x39180b41038cccaa1b4)) -
 ((W-WF+2)*(((T:ℤ)-H+1)*83982761-q*1042820966682) -
  (((T:ℤ)-H+1)*0xf2cce79b699b25a-q*0x390ad74cb729d4f5ee7)) -
 2*(uhE q T H n₀ n₁ n₃ a b +
  (a:ℤ)*(feeRows 8103 4023 441 22893:ℤ)*((T:ℤ)+4023*H+1))
def ug6 (q:ℕ)(upper:Bool)(t n₀ n₁ n₃ a:ℤ):ℤ:=
 if q=1 then
  if upper=false then
   -0x28cc80cc7f887020fb9+0x8689562eeffb09*t+96579660579444516*n₀+0xab8c2e35701c74*n₁-0xa171b1bf68fa64*n₃+296733420606*a
  else
   -0x28cc7878e0ac3a6da87+0x8689555cb2054f*t+96580251329842656*n₀+0xab8cb8cd059924*n₁-0xa16dfc67397a28*n₃+896479633182*a
 else
  if upper=false then
   -0x519901977a8524071be+75737300169817193*t+0x2ae3d6105f6f5fe*n₀+96572702113807408*n₁-90884958869009302*n₃+593466841212*a
  else
   -0x5198f0f03cccb8a075a+75737293115265269*t+0x2ae3e741ce66376*n₀+96573892611093904*n₁-90876804062065438*n₃+1792959266364*a
lemma unk (q:ℕ)(c:q=1\/q=2)(upper:Bool)(t:ℤ)(n₀ n₁ n₃ a b:ℕ)(d:n₀+n₁+n₃+a+b=2097152):
  ueB q (15324*A6430-1+882*(a:ℤ)+0*(235680-t)+3546*(n₃:ℤ))
   (t+5242874) ((if upper then 42 else 0)*q) n₀ n₁ n₃ a b =
  ug6 q upper t n₀ n₁ n₃ b:=by
 have part:(a:ℤ)=2097152-(n₀:ℤ)-n₁-n₃-b:=by omega
 rcases c with rfl | rfl<;>cases upper <;>
  norm_num[ueB,ug6,uhE,uc6,feeRows,A6430,
   uym.1,uym.2,uyn.1,uyn.2,
   uyo.1,uyo.2,uyp.1,uyp.2,
   uyq.1,uyq.2,uyr.1,uyr.2,
   uyk.1,uyk.2,uyl.1,uyl.2,part] <;>
  ring
private lemma usC (q:ℕ)(W WF:ℤ)(H n₀ n₁ n₃ b c:ℕ)(g:0<q)(f:H<=42*q)(p0:0<ueB q W WF 0 n₀ n₁ n₃ b c)(p1:0<ueB q W WF (42*q) n₀ n₁ n₃ b c):
  0<ueB q W WF H n₀ n₁ n₃ b c:=by
 have d:(42*(q:ℤ))*ueB q W WF H n₀ n₁ n₃ b c =
   ((42*(q:ℤ))-H)*ueB q W WF 0 n₀ n₁ n₃ b c +
   (H:ℤ)*ueB q W WF (42*q) n₀ n₁ n₃ b c:=by
  unfold ueB uhE uc6
  push_cast;ring
 by_contra! hle
 have e:42*(q:ℤ)*ueB q W WF H n₀ n₁ n₃ b c<=0:=
  mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
 have h1:0<=(H:ℤ):=Int.natCast_nonneg H;have h2:0<=42*(q:ℤ)-H:=by omega
 rcases (show 0<(H:ℤ)\/0<42*(q:ℤ)-H by omega) with a | a
 .have:=mul_pos a p1;have:=mul_nonneg h2 p0.le;omega
 .have:=mul_pos a p0;have:=mul_nonneg h1 p1.le;omega
def ulO (q:ℕ)(t n₀ n₁ n₃ a:ℤ):Prop:=
 0<ug6 q false t n₀ n₁ n₃ a /\
 0<ug6 q true t n₀ n₁ n₃ a
lemma usD (q:ℕ)(c:q=1\/q=2)(t n₀ n₁ n₃ b:ℕ)(h3:n₃<=t)(d:n₃<=96471)(a: ¬ulO q t n₀ n₁ n₃ b):
  1000*t+1275*(2*n₀+n₁)<=317987000+1200*n₃:=by
 unfold ulO at a
 push Not at a
 by_cases h0:0<ug6 q false t n₀ n₁ n₃ b
 .have h1:=a h0
  rcases c with rfl | rfl<;>unfold ug6 at h1<;>omega
 .have h1:ug6 q false t n₀ n₁ n₃ b<=0:=le_of_not_gt h0
  rcases c with rfl | rfl<;>unfold ug6 at h1<;>omega
def uj2 (u₀ u₁:I->K)(q:ℕ)(S:Finset K)(P:K->K[X])(Az:K->Finset I):Prop:=
 ∃ (Q:BiPoly (Polynomial K)) (E:Finset K),Q≠0/\Q.natDegree<=38985 /\
  E.card<=2097152*(42*q) /\
  (∀ j a,((Q.coeff j).coeff a).natDegree<=451091184*q) /\
  ubm Q wY<=41568495533 /\
  (∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0) /\
  (∀ z∈S,(ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(7662:ℤ)*((Az z).card-(A6430:ℤ))<=335115900)
private lemma un8 (W q T:ℕ)(h:1048575*22893<=W)(r:q*22893<=T+1):
  (linearDimension 1048575 W 4023 q T 22893 1:ℤ) =
   ((W:ℤ)+1)*(((T:ℤ)+1)*84021745-q*1043535329850) -
    (((T:ℤ)+1)*0xf2f77be9715fdef-q*0x39180b41038cccaa1b4):=by have a:=ulF 1048575 W 4023 q T 22893 1 (by decide) (by decide) h r;dsimp only at a;rw[uoy] at a;dsimp only at a;zify at a;linear_combination a
private lemma un5 (W WF q T H:ℕ)(c:WF<=W)(b:H<=T)(h:1048575*22888<=W-WF)(r:q*22888<=T-H+1):
  (linearDimension 1048575 (W-WF) 4022 q (T-H) 22888 2:ℤ) =
   ((W:ℤ)-WF+2)*(((T:ℤ)-H+1)*83982761-q*1042820966682) -
    (((T:ℤ)-H+1)*0xf2cce79b699b25a-q*0x390ad74cb729d4f5ee7):=by have a:=ulF 1048575 (W-WF) 4022 q (T-H) 22888 2 (by decide) (by decide) h r;dsimp only at a;rw[uov] at a;dsimp only at a;zify [c,b] at a;linear_combination a
private lemma usG
  {d:Type} [Field d] [CharP d 2]
  {c l:Type*} [Fintype c] [DecidableEq c] [Fintype l]
  {w W WF s q T H J:ℕ}(hw:1<w)(hs:1<=s)(hH:H<=T)(x:c ↪ d)(y:c->d[X])(hy: ∀ i,(y i).natDegree<=q)(k m b:c->ℕ)(f:l->c)(g:l->ℕ)(R₀:Finset c)(extra:ℕ)(aj: ∀ i∈R₀,∃ r,f r=i/\g r=extra)(marks: ∀ i,b i≠0 -> ∃ r,f r=i/\g r=b i)(h:KerDIdx w WF 1->d[X])(F:ContactPoly (Polynomial d))(ab:F = ∑ e,cC (h e)*ucS e.1)(height:mixed q F<=H)(aa:Irreducible F)(p:F.natDegree=1)(ac:contactDeriv F=0)(af:wdeg w F<=WF)(ap:w-1<=WF)(ak:Irreducible (liftCRat F))(al:totalDegree F=5)(o:(F.coeff 1).natDegree=4)(t: ∀ j,(F.coeff j).natDegree<=5)(ad: ∀ i,twOrdGE (localized (x i) (y i) h) (k i))(ae: ∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) h) a b≠0)(am: ∀ r,k (f r)=2)(an: ∀ r,evalXAt (F.coeff 1) (x (f r))≠0)(ag:(∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (f r)) s (g r) J (T+s*H))) +
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))):
  ∃ (Q:BiPoly (Polynomial d))(E:Finset d),Q≠0/\Q.natDegree<=J+4*s /\
   E.card<=Fintype.card l*H/\(∀ j a,((Q.coeff j).coeff a).natDegree<=T+s*H) /\
   ubm Q w+2*extra*R₀.card<=W+s*(WF-(w-1)) /\
   (∀ i,resultantOrder (m i) (k i) s<=lineOrd Q (x i) (y i)+(if i∈R₀ then 2*extra else 0)) /\
   ∀ z ∉ E,∀ (P:d[X])(Az:Finset c),P.natDegree<=w->evalContact (ubu F z) P=0 ->
    (∀ i,i∈Az↔P.eval (x i)=(y i).eval z) ->
    W<(∑ i,if i∈Az then 2*m i else 2*b i) ->
    BCHKSSubstitutionVanish.triEval Q z P=0:=by
 let JB:=W/(w-1)
 have ai:Fintype.card (ExceptionalRows Empty s JB T H Empty.elim)=0:=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.sum_empty]
 have ah:Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim)=0:=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.sum_empty]
 have ao:
   (∑ i,Fintype.card (Seeds (m i) s q T)) +
    (∑ r,Fintype.card (ubo.Tests (m (f r)) s (g r) J (T+s*H))) +
    Fintype.card (ExceptionalRows Empty s JB T H Empty.elim) +
    Fintype.card (TotalSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-5)) <
   Fintype.card (TotalSlots w W s q T J) +
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H))) +
    Fintype.card (ExceptionalColumns Empty s JB T H Empty.elim Empty.elim):=by
  rw[ai,ah,add_zero,add_zero];exact ag
 obtain ⟨u,v,n,td,pr,re,_⟩:=interpolate hw hs hH (le_refl JB) x y hy k m f
  (Empty.elim:Empty->c) g Empty.elim h F ab height aa p ac ak al t ad ae
  Empty.elim Empty.elim Empty.elim (fun x=> x.elim) (fun x=> x.elim)
  (fun x=> x.elim) (fun x=> x.elim) ao
 have deg:=udj.uq4 F (source q T u) s J (t 0) o.le td
 exact urR hw hs x y f (Empty.elim:Empty->c)
  R₀ extra k m b g Empty.elim Empty.elim aj (fun i hi=> Or.inl (marks i hi))
  h F ab height aa p ac af ap o ad am an
  u v n deg pr re Empty.elim (fun x=> x.elim) (fun x=> x.elim)
private lemma un7 {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(T H:ℕ)(l: ∀ i,f.k i<=3):
  (∑ i:I,uc6 q T H (ucC f i) (f.k i)) =
   uhE q T H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card
    (Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f).card:=by
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let d:=Finset.univ.filter fun i:I=> f.k i=1
 let a:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 let b:=regular f;let e:=Finset.univ.filter fun i:I=> f.k i=3
 have j: ∀ i:I,
   uc6 q T H (ucC f i) (f.k i) =
    (if i∈s0 then uc6 q T H 7662 0 else 0) +
    (if i∈d then uc6 q T H 7662 1 else 0) +
    (if i∈a then uc6 q T H 7662 2 else 0) +
    (if i∈b then uc6 q T H 8103 2 else 0) +
    (if i∈e then uc6 q T H 9435 3 else 0):=by
  intro i;have m:=l i
  have g (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  interval_cases hki:f.k i
  .have c:=g (by decide);simp[s0,d,a,b,e,hki,c,ucC]
  .have c:=g (by decide);simp[s0,d,a,b,e,hki,c,ucC]
  .by_cases hr:i∈regular f<;>simp[s0,d,a,b,e,hki,hr,ucC]
  .have c:=g (by decide);simp[s0,d,a,b,e,hki,c,ucC]
 simp only[j,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 rfl
private lemma urQ {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(b: ∀ i,f.k i<=3)(Az:Finset I):
  (f.WF:ℤ)-1048574 - ∑ i∈Az,(2*(f.k i:ℤ)-1)=G_val f.WF f.k Az:=by
 have a:(∑ i∈Az,(2*(f.k i:ℤ)-1)) =
   (((Az.filter fun i=> f.k i=1).card+3*(Az.filter fun i=> f.k i=2).card +
    5*(Az.filter fun i=> 3<=f.k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> f.k i=0).card:ℤ):=by
  have c (i:I):(2*(f.k i:ℤ)-1)=(if f.k i=1 then (1:ℤ) else 0) +
    (if f.k i=2 then 3 else 0)+(if 3<=f.k i then 5 else 0) -
    (if f.k i=0 then 1 else 0):=by
   have d:=b i;interval_cases f.k i<;>norm_num
  simp only[c,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val;rw[a,show ((wY-1:ℕ):ℤ)=1048574 by decide];ring
private lemma un6 {u₀ u₁:I->K} {q:ℕ}(f:Model u₀ u₁ q)(l: ∀ i,f.k i<=3)(r:5242874<=f.WF)(p:f.WF<=5671510)(Az:Finset I)(m:A6430<=Az.card)(d:three f ⊆ Az)(o:0<=G_val f.WF f.k Az):
  ufJ f < ∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:=by
 have g (i:I):
   (if i∈Az then 2*ucC f i else 2*ufg f i) =
    (if i∈Az then 15324 else 0)+(if i∈regular f then 882 else 0) +
    (if i∈three f then 3546 else 0):=by
  have s:=l i;have c (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  by_cases a:i∈Az
  .interval_cases hki:f.k i
   .have b:=c (by decide);simp[a,hki,b,three,ucC]
   .have b:=c (by decide);simp[a,hki,b,three,ucC]
   .by_cases hr:i∈regular f<;>simp[a,hki,hr,three,ucC]
   .have b:=c (by decide);simp[a,hki,b,three,ucC]
  .have nt:i ∉ three f:=fun ht=> a (d ht)
   by_cases hr:i∈regular f<;>simp[a,hr,nt,ufg]
 have j:((∑ i:I,if i∈Az then 2*ucC f i else 2*ufg f i:ℕ):ℤ) =
   15324*(Az.card:ℤ)+882*((regular f).card:ℤ)+3546*((three f).card:ℤ):=by
  simp only[g,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
   Finset.sum_const,smul_eq_mul];push_cast;ring
 have n:(ufJ f:ℤ) =
   15324*A6430-1+882*((regular f).card:ℤ)+3546*((three f).card:ℤ):=by
  unfold ufJ A6430;omega
 apply Int.ofNat_lt.mp;rw[j,n]
 have a:(1476660:ℤ)<=(Az.card:ℤ):=by exact_mod_cast m
 have e:(A6430:ℤ)=1476660:=rfl;rw[e];omega
private lemma usE (a b n₃:ℕ)(d:5242874<=a)(c:a<=5671510)(e:2097152-245000-289412<=b):
  let W:=15324*1476660+882*b+0*235680+3546*n₃-0*(a-5242874)-1
  1048575*22893<=W/\1048575*22888<=W-a/\a<=W:=by
 dsimp only;omega
private lemma usF (a c n₃ b:ℕ)(f:5242874<=a)(e:a<=5671510)(d:n₃<=96471)(g:b+882*c <=
   (15324*1476660+882*c+0*235680+3546*n₃-0*(a-5242874)-1) +
    4023*(a-1048574)):
  b<=41568495533:=by
 omega
lemma usB {u₀ u₁:I->K} {q:ℕ}(d:q=1\/q=2)(f:Model u₀ u₁ q)(y:5242874<=f.WF)(x:f.WF<=5671510)(height:mixed q f.F<=42*q)(g: ∀ i,f.k i<=3)(h3:count f.k 3<=f.WF-5242874)(aR:count f.k 0+count f.k 1<=245000+2*count f.k 3)(ao:(Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f).card +
   3*(three f).card<=289412)(ai:(three f).card<=96471)(S:Finset K)(P:K->K[X])(Az:K->Finset I)(deg: ∀ z∈S,(P z).natDegree<=wY)(aP: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)(aF: ∀ z∈S,A6430<=(Az z).card)(an: ∀ z∈S,∀ i,i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=u₀ i+z^q*u₁ i)(ac: ∀ z∈S,three f ⊆ Az z)(aq: ∀ z∈S,0<=G_val f.WF f.k (Az z))(ap: ∀ z∈S,G_val f.WF f.k (Az z)<=83300):
  uj2 u₀ u₁ q S P Az \/
   (1000*(f.WF-5242874)+1275*(2*count f.k 0+count f.k 1)<=317987000+1200*count f.k 3):=by
 let c:=Finset.univ.filter fun i:I=> f.k i=2/\i ∉ regular f
 have t:(three f).card=count f.k 3:=rfl
 have ag:count f.k 0+count f.k 1+count f.k 3+(regular f).card+c.card=2097152:=by
  have hp: ∀ i:I,
    (if f.k i=0 then 1 else 0)+(if f.k i=1 then 1 else 0) +
    (if f.k i=3 then 1 else 0)+(if i∈regular f then 1 else 0) +
    (if f.k i=2/\i ∉ regular f then 1 else 0)=1:=by
   intro i;have hk:=g i
   have e (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
   interval_cases hki:f.k i
   .simp[e (by decide)]
   .simp[e (by decide)]
   .by_cases hr:i∈regular f<;>simp[hr]
   .simp[e (by decide)]
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i (_:i∈Finset.univ)=> hp i)
  simp only[Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
   Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ,BinaryLargeGap.index_card] at hs
  have aE:(Finset.univ.filter fun i:I=> i∈regular f)=regular f:=by ext i;simp
  rw[aE] at hs;exact hs
 by_cases p:ulO q (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) c.card
 .left
  let H:=mixed q f.F;let T:=450922218*q;let W:=ufJ f
  have n:(W:ℤ) =
    15324*A6430-1+882*((regular f).card:ℤ) +
    0*(235680-((f.WF-5242874:ℕ):ℤ))+3546*(count f.k 3:ℤ):=by
   dsimp only[W,ufJ,A6430];rw[t];omega
  have ae:((f.WF-5242874:ℕ):ℤ)+5242874=(f.WF:ℤ):=by omega
  have aI:0<ueB q W f.WF 0 (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card:=by
   have he:=unk q d false (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card ag;rw[ite_eq_right Bool.false_ne_true,<- n,zero_mul,ae] at he;exact he.symm ▸ p.1
  have aJ:0<ueB q W f.WF (42*q) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card:=by
   have he:=unk q d true (f.WF-5242874:ℕ) (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card ag;rw[ite_eq_left rfl,<- n,ae] at he;exact he.symm ▸ p.2
  have v:0<ueB q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card:=
   usC q W f.WF H (count f.k 0) (count f.k 1) (count f.k 3) (regular f).card c.card
    (by rcases d with rfl | rfl<;>decide) height aI aJ
  have hT:H<=T:=height.trans (Nat.mul_le_mul_right q (by decide))
  have aQ:c.card+3*count f.k 3<=289412:=by rw[<- t];exact ao
  have am:2097152-245000-289412<=(regular f).card:=by omega
  obtain ⟨hsr,hcr,hWle⟩:=usE f.WF (regular f).card (three f).card y x am;have aN:q*22893<=T+1:=by rcases d with rfl | rfl<;>decide
  have aM:q*22888<=T-H+1:=by rcases d with rfl | rfl<;>omega
  have aC (i:I):
    uc6 q T H (ucC f i) (f.k i) =
     (Fintype.card (Seeds (ucC f i) 4023 q T):ℤ) -
      Fintype.card (Seeds (ucC f i-f.k i) 4022 q (T-H)):=by
   have hd:ucC f i<=9435:=by unfold ucC;split_ifs<;>omega
   have aK:q*(4023+2*ucC f i)<=T+1:=by rcases d with rfl | rfl<;>omega
   have aL:q*(4022+2*(ucC f i-f.k i))<=T-H+1:=by
    have:=Nat.sub_le (ucC f i) (f.k i);rcases d with rfl | rfl<;>omega
   have a:=udb (ucC f i) 4023 q T aK;have b:=udb (ucC f i-f.k i) 4022 q (T-H) aL;unfold uc6;zify [hT] at a b;linarith only[a,b]
  have aD:=(uki wY W 4023 q T 22893 (by decide) hsr).1
  have ax:=(uki wY (W-f.WF) 4022 q (T-H) 22888 (by decide) hcr).2
  have aO:=un8 W q T hsr aN;have aa:=un5 W f.WF q T H hWle hT hcr aM;let R:=↥(regular f);have ad:Fintype.card R=(regular f).card:=Fintype.card_coe _
  have ak (r:R):ucC f r.val=8103:=by
   have hr:=(Finset.mem_filter.mp r.property).2.1;simp[ucC,hr,r.property]
  have aj:
    (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 4023 441 22893 (T+4023*H))) =
     (regular f).card*(feeRows 8103 4023 441 22893*(T+4023*H+1)):=by
   exact uAE9 8103 4023 441 22893 (T+4023*H) (by decide)
    (by decide) _ (fun r:R=> ucC f r.val) ad ak
  have az:
    (∑ i:I,Fintype.card (Seeds (ucC f i) 4023 q T)) +
     (∑ r:R,Fintype.card (ubo.Tests (ucC f r.val) 4023 441 22893 (T+4023*H))) +
     Fintype.card (TotalSlots wY (W-wdeg wY f.F) 4022 q (T-mixed q f.F) (22893-5)) <
    Fintype.card (TotalSlots wY W 4023 q T 22893) +
     (∑ i:I,Fintype.card (Seeds (ucC f i-f.k i) 4022 q (T-H))):=by
   rw[aj,f.fw]
   have ah:
     (linearDimension wY (W-f.WF) 4022 q (T-H) 22888 2:ℤ) +
      2*((∑ i:I,uc6 q T H (ucC f i) (f.k i)) +
      ((regular f).card:ℤ)*(feeRows 8103 4023 441 22893:ℤ)*((T:ℤ)+4023*H+1)) <
     (linearDimension wY W 4023 q T 22893 1:ℤ):=by
    rw[un7 f T H g]
    change (linearDimension 1048575 (W-f.WF) 4022 q (T-H) 22888 2:ℤ)+_ <
     (linearDimension 1048575 W 4023 q T 22893 1:ℤ)
    rw[aO,aa];unfold ueB at v;dsimp only[T,H,W,c] at v ⊢;linarith only[v]
   simp only[aC,Finset.sum_sub_distrib,<- Nat.cast_sum] at ah
   have aw:(((regular f).card*(feeRows 8103 4023 441 22893*(T+4023*H+1)):ℕ):ℤ) =
     ((regular f).card:ℤ)*(feeRows 8103 4023 441 22893:ℤ)*((T:ℤ)+4023*H+1):=by
    push_cast;ring
   have h1:2*(Fintype.card (TotalSlots wY (W-f.WF) 4022 q (T-H) 22888):ℤ)<=
     (linearDimension wY (W-f.WF) 4022 q (T-H) 22888 2:ℤ):=by exact_mod_cast ax
   have h2:(linearDimension wY W 4023 q T 22893 1:ℤ)<=
     2*(Fintype.card (TotalSlots wY W 4023 q T 22893):ℤ):=by exact_mod_cast aD
   zify at *;linarith only[ah,aw,h1,h2]
  obtain ⟨Q,E,qn,qd,exc,zcap,wt,ord,roots⟩:=usG
   (w:=wY) (W:=W) (WF:=f.WF) (s:=4023) (q:=q) (T:=T) (H:=H) (J:=22893)
   (by decide) (by decide) hT BinaryIRSProfile.domain (linePow u₀ u₁ q)
   (ubx.ugF u₀ u₁ q) f.k (ucC f) (ufg f)
   (Subtype.val:R->I) (fun _=> 441) (regular f) 441
   (fun i hi=> ⟨⟨i,hi⟩,rfl,rfl⟩)
   (fun i hi=> by
    by_cases hr:i∈regular f
    .exact ⟨⟨i,hr⟩,rfl,by simp[ufg,hr]⟩
    .exact (hi (by simp[ufg,hr])).elim)
   f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.fw.le f.lower f.lifted
   (urD f.F f.slope (f.degree 0) f.quartic) f.quartic f.degree f.ord f.exactOrd
   (fun r=> (Finset.mem_filter.mp r.property).2.1)
   (fun r=> (Finset.mem_filter.mp r.property).2.2) az
  have al:E.card<=2097152*(42*q):=by
   have aB:Fintype.card R<=2097152:=by
    rw[ad];exact (Finset.card_le_univ _).trans (le_of_eq BinaryLargeGap.index_card)
   exact exc.trans (Nat.mul_le_mul aB height)
  have au: ∀ j a,((Q.coeff j).coeff a).natDegree<=451091184*q:=by
   intro j a;have:T+4023*H<=451091184*q:=by dsimp only[T,H];omega
   exact (zcap j a).trans this
  have av:ubm Q wY<=41568495533:=by
   have h1:ubm Q wY+882*(regular f).card <=
     W+4023*(f.WF-1048574):=by simpa only[show wY-1=1048574 by decide] using wt
   exact usF f.WF (regular f).card (three f).card (ubm Q wY) y x ai h1
  have ar: ∀ z∈S,z ∉ E->BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
   intro z hz he
   exact roots z he (P z) (Az z) (deg z hz) (aP z hz)
    (fun i=> by rw[udz];exact an z hz i)
    (un6 f g y x (Az z) (aF z hz) (ac z hz) (aq z hz))
  have aA: ∀ z∈S,(ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(7662:ℤ)*((Az z).card-(A6430:ℤ))<=335115900:=by
   intro z hz
   have ay (i:I):
     (15324:ℤ)+4023*ucU.charge (f.k i) +
      (if i∈three f then (3546:ℤ) else 0) <=
      lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
    have o:=ord i;have hk:=g i
    have e (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
    unfold resultantOrder ucC at o;unfold ucU.charge
    rw[min_eq_left hk]
    interval_cases h:f.k i
    .have m:=e (by decide);simp[h,m,three] at o ⊢;omega
    .have m:=e (by decide);simp[h,m,three] at o ⊢;omega
    .by_cases hr:i∈regular f<;>simp[h,hr,three] at o ⊢<;>omega
    .have m:=e (by decide);simp[h,m,three] at o ⊢;omega
   have l:=Finset.sum_le_sum (fun i (_:i∈Az z)=> ay i)
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (ac z hz),
    Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at l
   simp only[nsmul_eq_mul] at l;have aG:=urQ f g (Az z);have ab:=ap z hz;rw[<- aG] at ab;have aH:wY-1<=f.WF:=f.lower
   have af:(ubm Q wY:ℤ)+882*((regular f).card:ℤ) <=
     (15324*A6430-1+882*((regular f).card:ℤ) +
      0*(235680-((f.WF-5242874:ℕ):ℤ))+3546*((three f).card:ℤ)) +
     4023*((f.WF:ℤ)-1048574):=by
    have:=Int.ofNat_le.mpr wt
    push_cast [Nat.cast_sub aH] at this
    rw[n,<- t,show ((wY-1:ℕ):ℤ)=1048574 by decide] at this
    linarith only[this]
   have aa:(∑ i∈Az z,ucU.charge (f.k i)) = ∑ i∈Az z,(2*(f.k i:ℤ)-1):=
    Finset.sum_congr rfl fun i _=>by unfold ucU.charge;rw[min_eq_left (g i)]
   rw[aa] at l
   push_cast at l ab ⊢
   change _<=(335115900:ℤ);dsimp only[A6430] at af ⊢;linarith only[af,l,ab]
  exact ⟨Q,E,qn,qd.trans (by decide),al,au,av,ar,aA⟩
 .right
  exact usD q d (f.WF-5242874) (count f.k 0) (count f.k 1) (count f.k 3) c.card h3 ai p
