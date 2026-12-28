import ProximityPrize.SubmissionBinaryLower.NativeAlphaTerminalSlopeOrders6407
import ProximityPrize.SubmissionBinaryLower.BinPack16
import ProximityPrize.SubmissionBinaryLower.BandContact70
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossPlan430
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open Polynomial ubl ubY ucB ucP ujA
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
private theorem nz (x:K[X]) (h:x≠0):planeMap x≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
theorem NativeAlphaData.TerminalData.resultant_order {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E} {A:NativeAlphaData s p q R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r:K[X]}
  (data:A.TerminalData B r)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (x:L):
  ord x (ext (planeMap D.ResY))=11*ord x (ext (planeMap Ndom))+
   ord x (ext (planeMap (D.gj 2)))+ord x (ext (planeMap (alphaY (C A.eta) B.num B.den)))+
   4*ord x (ext data.S):=by
 have en (u:E) (hn:u≠0):ext u≠0:=(_root_.map_ne_zero ext).mpr hn
 let gamma:=ext (planeMap (C A.gamma))
 let a:=ext (planeMap (D.gj 2))
 let M:=ext (planeMap Ndom)
 let source:=ext (planeMap (alphaY (C A.eta) B.num B.den))
 let S:=ext data.S
 have gamman:=en _ (nz _ (C_ne_zero.mpr A.gamma_ne))
 have an:=en _ (nz _ D.ucc)
 have mn:=en _ (nz Ndom (fun z=> by
  have h:=udu
  rw[z,natDegree_zero] at h
  omega))
 have yn:source≠0:=en _ (nz _ (uic B.coprime).ne_zero)
 have sn:=en _ data.S_ne
 have ga:ord x gamma=0:=uiZ x _
 have res:ext (planeMap D.ResY)=gamma^4*M^11*a*source*S^4:=by
  simpa only [gamma,a,M,source,S,map_mul,map_pow] using congrArg ext (data.resultant p2 q2 r2)
 have v:=congrArg (ord x) res
 rw[ord_mul x (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 gamman) (pow_ne_zero 11 mn)) an) yn)
   (pow_ne_zero 4 sn),
  ord_mul x (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 gamman) (pow_ne_zero 11 mn)) an) yn,
  ord_mul x (mul_ne_zero (pow_ne_zero 4 gamman) (pow_ne_zero 11 mn)) an,
  ord_mul x (pow_ne_zero 4 gamman) (pow_ne_zero 11 mn),ord_pow x gamman,ord_pow x mn,
  ord_pow x sn,ga] at v
 simpa only [Nat.cast_ofNat,mul_zero,zero_add] using v
theorem uAPz {D:ubN} (i:I) (x:L)
  (ix:x=jK (BinaryIRSProfile.domain i)):
  ((ubN.u05 (D.k i):ℕ):ℤ)≤ ord x (ext (planeMap D.ResY)):=by
 rw[ix,ucj,←eq_rootMultiplicity_map (jK).injective]
 exact_mod_cast (le_rootMultiplicity_iff D.ResY_ne_zero).mpr (D.uAkS i)
theorem uDiB {D:ubN} (i:I) (three:D.k i=3)
  (primitive:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (x:L) (ix:x=jK (BinaryIRSProfile.domain i)):
  ord x (ext (planeMap (D.gj 2)))=1:=by
 rw[ix,ucj,←eq_rootMultiplicity_map (jK).injective]
 exact_mod_cast (u2c i three primitive).2.2.2
theorem uDiD {D:ubN} (i:I) (three:D.k i=3)
  (bn:D.gj 1≠0) (x:L) (ix:x=jK (BinaryIRSProfile.domain i)):
  2≤ ord x (ext (planeMap (D.gj 1)))-1:=by
 have h:=(le_rootMultiplicity_iff bn).mpr (ul2 (D:=D) i)
 rw[three] at h
 have e:3≤ ord x (ext (planeMap (D.gj 1))):=by
  rw[ix,ucj,←eq_rootMultiplicity_map (jK).injective]
  exact_mod_cast h
 linarith only[e]
theorem uBO9 {D:ubN} (i:I) (two:D.k i=2) (x:L)
  (ix:x=jK (BinaryIRSProfile.domain i)):
  if terminalExceptional D i then 1≤ ord x (ext (planeMap (D.gj 2)))
  else ord x (ext (planeMap (D.gj 2)))=0:=by
 rw[ix,ucj,←eq_rootMultiplicity_map (jK).injective]
 unfold terminalExceptional
 rw[two]
 by_cases h:(D.gj 2).eval (BinaryIRSProfile.domain i)=0
 ·rw[if_pos ⟨rfl,h⟩]
  exact_mod_cast (rootMultiplicity_pos D.ucc).mpr h
 ·rw[if_neg (fun e=> h e.2),rootMultiplicity_eq_zero h,Nat.cast_zero]
end ProximityPrize.SubmissionBinaryLower.ubQ
end
section
namespace ProximityPrize.SubmissionBinaryLower.uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd ueF udC ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => LocalPoly (Polynomial K)
noncomputable local instance tailOne : CommRing (Polynomial K) := AddMonoidAlgebra.commRing
noncomputable local instance tailTwo : CommRing (Polynomial (Polynomial K)) := AddMonoidAlgebra.commRing
noncomputable local instance tailThree : CommRing (Fibre K) := AddMonoidAlgebra.commRing
open ug8 ukL
variable {U:Type*} [AddCommGroup U] [Module K U]
theorem uBi5 (F:(Fibre K)[X]) (a L:Fibre K)
  (g:U →ₗ[K] (Fibre K)[X]) (Q:ℕ→U →ₗ[K] Fibre K) (u:U)
  (mR J T H d b:ℕ) (hT:H≤ T) (hd:d≤ J)
  (hF: ∀ j,Bounds (F.coeff (j+1)) (2*(j+1)) 5 H)
  (ha:Bounds a 0 5 0) (hL:Bounds L 0 d H)
  (hG: ∀ j,j<b → Bounds ((g u).coeff j) (mR+2*j) J T)
  (hQ: ∀ i< b,Bounds (Q i u) (mR+2*i) (J+5*i-d) (T+i*H-H)):
  ∀ i< b,errorTerm F a L g Q i u∈supp (ugH mR J T H i):=by
 have step (i:ℕ) (hi:i≤ b) (j:ℕ) (hj:i+j<b):
   Bounds ((layer F a g Q i u).coeff j) (mR+2*(i+j)) (J+5*i) (T+i*H):=by
  induction i generalizing j with
  | zero=> simpa [layer] using hG j (by omega)
  | succ i ih=>
   have ha':=ha.mul (ih (by omega) (j+1) (by omega))
   have hf':=(hF j).mul (hQ i (by omega))
   change Bounds (((Polynomial.C a*(layer F a g Q i u)-F*Polynomial.C (Q i u)).divX).coeff j) _ _ _
   rw[coeff_divX,coeff_sub,coeff_C_mul,coeff_mul_C]
   apply (ha'.mono (by omega) (by omega) (by rw[Nat.succ_mul];omega)).sub
   apply hf'.mono (by omega) (by omega) (by rw[Nat.succ_mul];omega)
 intro i hi
 apply (in_box _ _ _ _).mpr
 have one:=step i hi.le 0 (by omega)
 have two:=hL.mul (hQ i hi)
 change Bounds (((layer F a g Q i u).coeff 0)-L*(Q i u)) _ _ _
 apply (one.mono (by omega) le_rfl le_rfl).sub
 exact two.mono (by omega) (by omega) (by omega)
variable {s J T H d b:ℕ}
theorem uBlY (F:(Fibre K)[X]) (a L:Fibre K) (g:U →ₗ[K] (Fibre K)[X])
  (v:U × ut0 K s J T H d b) (hH:H≤ T) (hd:d≤ J)
  (hF: ∀ j,Bounds (F.coeff (j+1)) (2*(j+1)) 5 H)
  (ha:Bounds a 0 5 0) (hL:Bounds L 0 d H)
  (hG: ∀ j,j<b → Bounds ((g v.1).coeff j) (s+2*j) J T)
  (zero:urh F a L g v=0):remainderConditions F a L b (g v.1):=
 by
  let gg:=g.comp (LinearMap.fst K U (ut0 K s J T H d b))
  let qq:=u8J (K:=K) (U:=U) (s:=s) (J:=J) (T:=T) (H:=H) (d:=d) (b:=b)
  have cov:=uBi5 F a L gg qq v s J T H d b hH hd hF ha hL hG (uAkp v)
  exact uAhl F a L gg qq b (ugH s J T H) v cov zero

theorem restore {A:Type*} [CommRing A] (F:A[X]) (a L:A) (eq:F.coeff 0=a*L)
    (n:ℕ) (G V:A[X]) (h:remainderConditions F a L n G) :
    remainderConditions F a L n (G+F*V):=by
  induction n generalizing G V with
  | zero=> exact True.intro
  | succ n ih =>
    obtain ⟨q,hq,hs⟩:=h
    refine ⟨q+a*V.coeff 0,?_,?_⟩
    · rw[coeff_add,mul_coeff_zero,eq,hq]
      ring
    have aux:Polynomial.C a*(G+F*V)-F*Polynomial.C (q+a*V.coeff 0) =
        Polynomial.C a*G-F*Polynomial.C q+(F*(Polynomial.C a*V.divX))*Polynomial.X := by
      have e:=V.divX_mul_X_add
      rw[map_add,map_mul]
      linear_combination -F*Polynomial.C a*e
    have hd (Q:A[X]) : (Q*Polynomial.X).divX=Q := by ext j; rw[coeff_divX,coeff_mul_X]
    rw[aux,divX_add,hd]
    exact ih _ _ hs
end
end ProximityPrize.SubmissionBinaryLower.uia

namespace ProximityPrize.SubmissionBinaryLower.uia
open Polynomial ubi ubw uck
open ukq urm ucz uf8
open ukd ueF udC ufW
open scoped BigOperators
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
noncomputable section
variable {K:Type*} [Field K]
local notation "R" => Polynomial K
local notation "LP" => LocalPoly (Polynomial K)
noncomputable local instance : CommRing (Polynomial K) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial K)) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Fibre K) := AddMonoidAlgebra.commRing
open scoped Classical
open ucK ug8
def pad (J:ℕ):ℕ:=2*J+1
abbrev Pick (m M s r J q T:ℕ) :=
  {a:Seeds m s q T // chosen M r J a.1.1}
def uo0 (J s r:ℕ):ℕ:=if r<s then J else J+s
abbrev RV (K:Type*) {I:Type*} (M r:I→ℕ) (J s q T:ℕ) :=
  (i:I) → Pick (pad J) (M i) s (r i) (uo0 J s (r i)) q T → K
abbrev AV (K:Type*) {I:Type*} (M k r:I→ℕ) (J s q T H:ℕ) :=
  (i:I) → Pick (pad J-k i) (M i-k i) (s-1) (r i) (uo0 J s (r i)-5) q (T-H) → K

def includeV {m M s r J q T:ℕ} :
    (Pick m M s r J q T → K) →ₗ[K] (Seeds m s q T → K) :=
  LinearMap.pi fun a => if h:chosen M r J a.1.1 then LinearMap.proj ⟨a,h⟩ else 0

theorem uAhN {m M s r J q T:ℕ} (v:Pick m M s r J q T → K)
    (i:LocalBasisIdx m s) (hn:decode (localWidth q T) (includeV v) i≠0) :
    chosen M r J i.1 := by
  by_contra bad
  apply hn
  have e: (fun j => includeV v ⟨i,j⟩) = (0:Fin (localWidth q T i)→K) := by
    funext j
    simp [includeV,bad]
  unfold decode
  rw[e,map_zero]
  rfl

theorem uCOA {m M s r J q T:ℕ} (v:Pick m M s r J q T → K)
    (z:∀i,decode (localWidth q T) (includeV v) i=0) : v=0 := by
  funext a
  rcases a with ⟨⟨i,j⟩,h⟩
  have e:=congrArg (fun p:K[X] => p.coeff j.val) (z i)
  simp only [uAAY,coeff_zero] at e
  simpa [includeV,h] using e

variable {I:Type*} {w W WF J s q T H:ℕ}
variable (M k r:I→ℕ) (x:I→K) (y:I→K[X]) (fc:KerDIdx w WF 1→K[X])

def injectAll :
    AV K M k r J s q T H →ₗ[K] ucz.Aux K (fun _=>pad J) k s 1 q T H :=
  LinearMap.pi fun i => includeV.comp (LinearMap.proj i)

def system :
    (Global K w W s q T × AV K M k r J s q T H) →ₗ[K] RV K M r J s q T :=
  LinearMap.pi fun i => LinearMap.pi fun a =>
   (LinearMap.proj a.1).comp ((LinearMap.proj i).comp
    ((primary (fun _=>pad J) k x y fc).comp
     ((LinearMap.fst K _ _).prod ((injectAll M k r).comp (LinearMap.snd K _ _)))))

def evalV {m s q T:ℕ} : (Seeds m s q T → K) →ₗ[K] (Fibre K)[X] where
  toFun v:=multiplier (decode (localWidth q T) v)
  map_add' a b:=by simp only[multiplier,decode_add,locC,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' a b:=by
    simp only[multiplier,uASx,locC,map_mul,mul_assoc,←Finset.mul_sum]
    rw[Algebra.smul_def];rfl

def residual (i:I) :
    (Global K w W s q T × AV K M k r J s q T H) →ₗ[K] (Fibre K)[X] :=
  (localSource (x i) (y i)).comp (LinearMap.fst K _ _) -
    (LinearMap.mulLeft K (localized (x i) (y i) fc)).comp
     (evalV.comp ((LinearMap.proj i).comp ((injectAll M k r).comp (LinearMap.snd K _ _))))

variable [CharP K 2]
theorem uDHe (hw:0<w) (hs:1≤s) (hJ:5≤J) (ht:H≤T)
    (hM:∀i,M i≤pad J)
    (hy:∀i,(y i).natDegree≤q)
    (bf:∀e,fc e≠0 → uck.grade e.1≤5)
    (hf:mixed q (∑ e,cC (fc e)*ucS e.1)≤H)
    (u:Global K w W s q T × AV K M k r J s q T H)
    (bg:∀e,decode (width q T) u.1 e≠0 → uck.grade e.1≤J)
    (hu:system M k r x y fc u=0) (i:I) :
    twOrdGE (residual M k r x y fc i u) (M i) ∧
    ∀ _ : r i<s, ∀a,a≤uo0 J s (r i) → Bounds ((residual M k r x y fc i u).coeff a) (r i+2*a) (uo0 J s (r i)) T := by
  have hj:J≤uo0 J s (r i):=by unfold uo0; split <;>omega
  have step:=uBUo (k:=k i) (r:=r i) hw hs (hJ.trans hj) ht (hM i) (x i) (y i) (hy i) fc
     (decode (width q T) u.1) (decode (localWidth q (T-H)) (includeV (u.2 i)))
     bf (fun e he => (bg e he).trans hj) (fun j h => (uAhN _ _ h).2) hf
     (u0F (fun e:KerDIdx w W s => q*uck.grade e.1) T u.1)
     (u0F (fun e:LocalBasisIdx (pad J-k i) (s-1) => q*localWeight e.1)
      (T-H) (includeV (u.2 i)))
  have checked:=(step (by
    intro j hj n hn
    have hl:n<localWidth q T j:=by unfold localWidth;omega
    exact congrFun (congrFun hu i) ⟨⟨j,n,hl⟩,hj⟩))
  exact ⟨checked.1,fun h a ha => checked.2 a (by unfold pad; rw[uo0,if_pos h] at ha ⊢;omega)⟩
end
end ProximityPrize.SubmissionBinaryLower.uia
end
section
namespace ProximityPrize.SubmissionBinaryLower.uAQb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private theorem charge_gap (wf:ℕ) (k:I→ℕ) (Az:Finset I):
  (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (k i)=G_val wf k Az:=by
 classical
 have hsum:(∑ i∈Az,ucU.charge (k i)) =
   (((Az.filter fun i=> k i=1).card+3*(Az.filter fun i=> k i=2).card +
    5*(Az.filter fun i=> 3≤k i).card:ℕ):ℤ) -
   ((Az.filter fun i=> k i=0).card:ℤ):=by
  have term (i:I):ucU.charge (k i)=(if k i=1 then (1:ℤ) else 0) +
    (if k i=2 then 3 else 0)+(if 3≤k i then 5 else 0) -
    (if k i=0 then 1 else 0):=by
   unfold ucU.charge;split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val
 rw[hsum]
 ring
noncomputable def excTwo {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i:I=> f.k i=2∧exceptional f i
private theorem ue9 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=(uc1.exceptions f).card:=rfl
private theorem ud4 {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):
  (excTwo f).card=exceptionalCount f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i=> ¬exceptional f i)=regular f:=by unfold B regular;rw[Finset.filter_filter]
 have e:B.filter (exceptional f)=excTwo f:=by unfold B excTwo;rw[Finset.filter_filter]
 rw[s,e] at eq
 have hec:exceptionalCount f=B.card-(regular f).card:=rfl
 omega
private theorem ufr:(∑ i∈Finset.range 1,((3400:ℤ)+3*i+1))=3401:=by
 decide +kernel
private theorem uf7:
  (∑ i∈Finset.range 1,((3400:ℤ)+3*i+1)*(2*(i:ℤ)+18905+5*i+1))=64299306:=by
 decide +kernel
private theorem tail_debt (n T H:ℕ) (ht:H≤T):
  (Fintype.card (ExceptionalRows (Fin n) 3400 18905 T H (fun _=> 1)):ℤ) -
   Fintype.card (ExceptionalColumns (Fin n) 3400 18905 T H (fun _=> 1) (fun _=> 2)) ≤
   n*(6802*((T:ℤ)+1)+64299306*H):=by
 have single:
   (∑ i:Fin 1,(((testBox 3400 18905 T H i.val).card:ℤ)-(auxBox 3400 18905 T H 2 i.val).card)) ≤
    6802*((T:ℤ)+1)+64299306*H:=by
  have hsum:(∑ i∈Finset.range 1,((3400:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(18905+5*(i:ℤ)+1)*H)) =
    6802*((T:ℤ)+1)+64299306*H:=by
   have hsplit:(∑ i∈Finset.range 1,((3400:ℤ)+3*i+1)*(2*((T:ℤ)+i*H+1)+(18905+5*(i:ℤ)+1)*H)) =
     (2*((T:ℤ)+1))*(∑ i∈Finset.range 1,((3400:ℤ)+3*i+1)) +
     (H:ℤ)*(∑ i∈Finset.range 1,((3400:ℤ)+3*i+1)*(2*(i:ℤ)+18905+5*i+1)):=by
    rw[Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;ring
   rw[hsplit,ufr,uf7];ring
  rw[← hsum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum;intro i _
  unfold testBox auxBox;rw[card_box,card_box]
  have h1:H≤T+i.val*H:=ht.trans (Nat.le_add_right ..)
  have h2:2≤18905+5*i.val:=by omega
  push_cast [Nat.cast_sub h1,Nat.cast_sub h2]
  have nn:0≤((3400:ℤ)+3*(i:ℕ)+1)*(2*(H:ℤ)):=by positivity
  nlinarith only[nn]
 have hr:(Fintype.card (ExceptionalRows (Fin n) 3400 18905 T H (fun _=> 1)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((testBox 3400 18905 T H i.val).card:ℤ)):=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ExceptionalColumns (Fin n) 3400 18905 T H (fun _=> 1) (fun _=> 2)):ℤ) =
   (n:ℤ)*(∑ i:Fin 1,((auxBox 3400 18905 T H 2 i.val).card:ℤ)):=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,← mul_sub,← Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
noncomputable def weight {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(5200*A+1560*(regular f).card+1300*(three f).card+1*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 5200+(if i∈regular f then 1560 else 0)+(if i∈three f then 1300 else 0)+(if i∈excTwo f then 1 else 0)
noncomputable def missDepth {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then 1560 else 0)+(if i∈excTwo f then 1 else 0)
def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 (21903706239:ℤ)-3120*(n₀+n₁)-520*n₃-3118*E
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m 3400:ℤ)*(T+1)-q*(localMoment m 3400) -
  ((rankKerD (m-k) 3399:ℤ)*((T:ℤ)-H+1)-q*(localMoment (m-k) 3399))
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 let T:ℤ:=551328741*q
 (W+1)*((T+1)*52728153-q*498399682256-h*6553556100) -
  (T+1)*522609357196905200+q*6100909496638342925700+h*118232655486408373050 -
  tau*((T+1)*6553556100-q*112755570366600-h*11142683036100)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 let T:ℤ:=551328741*q
 (W-WF+2)*((T-H+1)*52699049-q*497992836350-h*6547776100) -
  (T-H+1)*522182748826840299+q*6094328290623164297750+h*118097482301282138050 -
  tau*((T-H+1)*6547776100-q*112626659030000-h*11129581703900)
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 let T:ℕ:=551328741*q
 n₀*localCost q T H 5200 0 +
 n₁*localCost q T H 5200 1 +
 nₑ*localCost q T H 5201 2 +
 nᵣ*localCost q T H 6760 2 +
 n₃*localCost q T H 6500 3 +
 nᵣ*(feeRows 6760 3400 1560 15505)*((T:ℤ)+3400*H+1) +
 nₑ*(6802*((T:ℤ)+1)+64299306*H)
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau:ℤ):ℤ:=
 let W:=affineWeight n₀ n₁ n₃ E
 sourcePart q h W tau-cofactorPart q H h W (t+5242874) tau -
  2*groupedDebt q H n₀ n₁ n₃ (2097152-n₀-n₁-n₃-E) E
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 1048575*(15505+3400)+3400*tau≤affineWeight n₀ n₁ n₃ E ∧
 1048575*(15505+3400-5)+3399*tau≤affineWeight n₀ n₁ n₃ E-(t+5242874) ∧
 0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau ∧
 0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1∨q=2) (t n₀ n₁ n₃ E tau:ℤ)
  (hn0:0≤n₀) (hn1:0≤n₁) (hv:0≤n₃) (he:0≤E) (hz:0≤tau)
  (plane:t+2*(n₀+n₁)≤522962) (ec:E+3*n₃≤275570)
  (tight42:1000*t+1317*(n₀+n₁)≤319855000+1145*n₃) (upper:t≤421126) (ht:tau≤t)
  (row:281988*1000000≤1000000*t+2244772*n₀+1122289*n₁-1101832*n₃-109671*tau+128*E):
  udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 ·unfold affineWeight
  linarith only[hn0,hn1,hv,he,hz,ec,tight42,upper,ht,plane]
 all_goals
  rcases hq with rfl | rfl <;>
   norm_num[rawMargin,affineWeight,sourcePart,cofactorPart,groupedDebt,
    localCost,feeRows,uf4.regularCost,
    uA5R.1,uA5R.2,
    uA5Q.1,uA5Q.2,
    uA5S.1,uA5S.2,
    uA5P.1,uA5P.2,
    uA61.1,uA61.2,
    uA60.1,uA60.2,
    uA6l.1,uA6l.2,
    uA6k.1,uA6k.2] <;>
   linarith only[row,hn0,hn1,hv,he,hz,ec,ht,upper,tight42]
theorem ugr (q H h:ℕ) (hq:q=1∨q=2)
  (hlo:5*q≤H) (hhi:H≤42*q) (hseed:h+5*q≤H)
  (t n₀ n₁ n₃ E tau:ℤ) (pass:udx q t n₀ n₁ n₃ E tau):
  0 < rawMargin q H h t n₀ n₁ n₃ E tau:=by
 obtain ⟨_,_,c0,c1,c2⟩:=pass
 have p0:0 < rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau:=c0
 have p1:0 < rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau:=c1
 have p2:0 < rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau:=c2
 have eq:37*(q:ℤ)*rawMargin q H h t n₀ n₁ n₃ E tau =
   (42*(q:ℤ)-H)*rawMargin q (5*q) 0 t n₀ n₁ n₃ E tau +
   ((H:ℤ)-5*q-h)*rawMargin q (42*q) 0 t n₀ n₁ n₃ E tau +
   (h:ℤ)*rawMargin q (42*q) (37*q) t n₀ n₁ n₃ E tau:=by
  unfold rawMargin sourcePart cofactorPart groupedDebt localCost;push_cast;ring
 have qp:0<q:=by rcases hq with rfl | rfl<;>decide
 have a:0≤42*(q:ℤ)-H:=by omega
 have b:0≤(H:ℤ)-5*q-h:=by omega
 have c:0≤(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0≤37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H∨0<(H:ℤ)-5*q-h∨0<(h:ℤ) by omega) with e | e | e
 ·have ap:=mul_pos e p0;have bp:=mul_nonneg b p1.le;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_pos e p1;have cp:=mul_nonneg c p2.le;omega
 ·have ap:=mul_nonneg a p0.le;have bp:=mul_nonneg b p1.le;have cp:=mul_pos e p2;omega
private theorem uf1 (nr n₀ n₁ n₃ E:ℕ) (part:n₀+n₁+n₃+nr+E=2097152):
  ((2*(5200*1476980+1560*nr+1300*n₃+1*E)-1:ℕ):ℤ) =
   affineWeight n₀ n₁ n₃ E:=by
 have pos:1≤2*(5200*1476980+1560*nr+1300*n₃+1*E):=by omega
 zify [pos];unfold affineWeight;omega
private theorem ugs {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (Az:Finset I) (many:A≤Az.card) (forced:three f ⊆ Az):
  weight f < ∑ i:I,if i∈Az then 2*primaryDepth f i else 2*missDepth f i:=by
 classical
 have split (i:I):
   (if i∈Az then 2*primaryDepth f i else 2*missDepth f i) =
    (if i∈Az then 2*5200 else 0) +
    (if i∈regular f then 2*1560 else 0) +
    (if i∈three f then 2*1300 else 0) +
    (if i∈excTwo f then 2*1 else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,primaryDepth]
  ·have nt:i ∉ three f:=fun ht=> hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,missDepth]
 have hsum (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight;have hA:A=1476980:=rfl;rw[hA] at many ⊢
 exact (fun a r t e (ha:1476980≤a)=>
  (by omega:2*(5200*1476980+1560*r+1300*t+1*e)-1 <
   a*(2*5200)+r*(2*1560)+t*(2*1300)+e*(2*1)))
  Az.card (regular f).card (three f).card (excTwo f).card many
private theorem order_at (k r t e l:ℕ) (hk:k≤3)
  (eq:resultantOrder (5200+r+t+e) k 3400≤l+2*r):
  (2*5200:ℤ)+2*(t:ℤ)+2*(e:ℤ)+3400*(2*(k:ℤ)-1)≤(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq<;>omega
private theorem ugl (w wf nr nt ne:ℕ) (h1:wf≤5664000) (h2:ne+3*nt≤275570)
  (h3:w+2*1560*nr≤2*(5200*1476980+1560*nr+1300*nt+1*ne)-1+3400*(wf-1048574)):
  w≤31291866003:=by
 omega
private theorem ufw {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  (hi:f.WF≤5664000) (charge:(excTwo f).card+3*(three f).card≤275570)
  (wt:ubm Q wY+2*1560*(regular f).card≤weight f+3400*(f.WF-(wY-1))):
  ubm Q wY≤31291866003:=by
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at wt
 unfold weight at wt
 have hA:A=1476980:=rfl
 rw[hA] at wt
 exact ugl _ _ _ _ _ hi charge wt
private theorem ufv {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
  {Az:Finset I} (kcap: ∀ i,f.k i≤3) (forced:three f ⊆ Az) (hexc:(excTwo f).card≤275570)
  (wt:ubm Q wY+2*1560*(regular f).card≤weight f+3400*(f.WF-(wY-1)))
  (ordQ: ∀ i,resultantOrder (primaryDepth f i) (f.k i) 3400≤lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 3120 else 0))
  (gapHi:G_val f.WF f.k Az<80501):
  (ubm Q wY:ℤ) -
   (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(5200:ℤ)*((Az.card:ℤ)-(A:ℤ))≤274251140:=by
 classical
 have site (i:I):
   (10400:ℤ)+(if i∈three f then (2600:ℤ) else 0)+(if i∈excTwo f then (2:ℤ) else 0)+3400*(2*(f.k i:ℤ)-1) ≤
    lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=order_at (f.k i) (if i∈regular f then 1560 else 0) (if i∈three f then 1300 else 0)
   (if i∈excTwo f then 1 else 0)
   (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
   (by simpa only [primaryDepth,mul_ite,mul_zero] using ordQ i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have sumL:=Finset.sum_le_sum (s:=Az) (fun i _=> site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,← Finset.mul_sum] at sumL
 simp only[nsmul_eq_mul] at sumL
 have cg:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (f.k i):=
  (charge_gap f.WF f.k Az).symm
 have chEq:(∑ i∈Az,ucU.charge (f.k i)) = ∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (kcap i)]
 rw[chEq] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have wI:(ubm Q wY:ℤ)+3120*((regular f).card:ℤ) ≤
   2*(5200*1476980+1560*((regular f).card:ℤ)+1300*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1+3400*((f.WF:ℤ)-1048574):=by
  have h:=Int.ofNat_le.mpr wt;have hwf:=f.lower;rw[hw] at h hwf
  have hpos:1≤2*(5200*1476980+1560*(regular f).card+1300*(three f).card+1*(excTwo f).card):=
   (fun r t e=> (by omega:1≤2*(5200*1476980+1560*r+1300*t+1*e))) _ _ _
  have hW:(weight f:ℤ)=2*(5200*1476980+1560*((regular f).card:ℤ)+1300*((three f).card:ℤ)+1*((excTwo f).card:ℤ))-1:=by
   unfold weight;have hA:A=1476980:=rfl;rw[hA];zify [hpos]
  push_cast [Nat.cast_sub hwf] at h;linarith only[h,hW]
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))≤80500:=by omega
 have hEC:((excTwo f).card:ℤ)≤275570:=by exact_mod_cast hexc
 have hFitExc:(0:ℤ)≤((Az ∩ excTwo f).card:ℤ):=by positivity
 change _-_+2*(5200:ℤ)*((Az.card:ℤ)-(1476980:ℕ))≤(274251140:ℕ)
 push_cast at sumL hG ⊢;linarith only[wI,sumL,hG,hEC,hFitExc]
private theorem ugm {u₀ u₁:I→K} {q:ℕ}
  (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i≤3):
  (∑ i:I,localCost q T H (primaryDepth f i) (f.k i)) =
   (count f.k 0:ℤ)*localCost q T H 5200 0 +
   (count f.k 1:ℤ)*localCost q T H 5200 1 +
   (exceptionalCount f:ℤ)*localCost q T H 5201 2 +
   ((regular f).card:ℤ)*localCost q T H 6760 2 +
   (count f.k 3:ℤ)*localCost q T H 6500 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=> f.k i=0
 let s1:=Finset.univ.filter fun i:I=> f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=> f.k i=3
 have hpart: ∀ i:I,
   localCost q T H (primaryDepth f i) (f.k i) =
   (if i∈s0 then localCost q T H 5200 0 else 0) +
   (if i∈s1 then localCost q T H 5200 1 else 0) +
   (if i∈s2e then localCost q T H 5201 2 else 0) +
   (if i∈s2r then localCost q T H 6760 2 else 0) +
   (if i∈s3 then localCost q T H 6500 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=> h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=> h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=> h (Finset.mem_filter.mp ht).2
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,primaryDepth]
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=> hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,ht,primaryDepth]
 simp only[hpart,Finset.sum_add_distrib,← Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[ud4];rfl
private theorem ugg {α:Type*} (s:Finset α) (f g:α→ℕ):
  (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
private theorem uex (S:Finset I):
  ∃ r:Fin S.card→I,(∀ j,r j∈S)∧(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=> (e r).val,fun r=> (e r).property, ?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈regular f):f.k i=2 ∧
  evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0∧primaryDepth f i=6760∧missDepth f i=1560:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=> (by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=> fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2, ?_, ?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q)
  (i:I) (h:i∈excTwo f):f.k i=2∧exceptional f i∧missDepth f i=1:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nr:i ∉ regular f:=fun hr=> (Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h]⟩
private theorem exc_tail {u₀ u₁:I→K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤H) (i:I) (hi:i∈excTwo f):
  ∃ L:Fibre K,L≠0∧Bounds L 0 2 H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(Polynomial.X:Fibre K)^(2+1)*L:=by
 obtain ⟨k,ex,_⟩:=exc_site f i hi
 obtain ⟨L,n,b,e⟩:=ukE f height i ex
 rw[k] at b e;exact ⟨L,n,b,e⟩
private theorem depth_le {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
  primaryDepth f i≤8061:=by
 unfold primaryDepth;split_ifs<;>omega
private theorem ugn {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i≤3):
  count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152 ∧
  (three f).card=count f.k 3:=by
 classical
 have sumk:=ucg.sum_by_k (Finset.univ:Finset I) f.k kcap (fun _=> 1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at sumk
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at sumk
 have regs:(regular f).card≤count f.k 2:=by
  unfold regular count;apply Finset.card_le_card;intro i hi'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi').2.1⟩
 have h3:(three f).card=count f.k 3:=by unfold three count;congr 1
 refine ⟨?_,h3⟩
 have hec:exceptionalCount f=count f.k 2-(regular f).card:=rfl
 exact (fun a b c d r e (h1:2097152=a+b+c+d) (h2:r≤c) (h3:e=c-r)=>
  (by omega:a+b+d+r+e=2097152)) _ _ _ _ _ _ sumk regs hec
private theorem three_mem {u₀ u₁:I→K} {q:ℕ} (f:Model u₀ u₁ q) {i:I} (hi:i∈three f):
  f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
private theorem hT_aux {q H:ℕ} (hq:q=1∨q=2) (hH:H≤42*q):H≤551328741*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugy {wf r t e:ℕ} (h:wf≤5664000):
  wf≤2*(5200*1476980+1560*r+1300*t+1*e)-1:=by omega
private theorem ugw {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(15505+3400)+h*3400≤551328741*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugv {q H h:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hseed:h+5*q≤H):
  q*(15505+3400-5)+h*3399≤551328741*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
  (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem ugp {q pd:ℕ} (hq:q=1∨q=2) (hd:pd≤8061):
  q*(3400+2*pd)≤551328741*q+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugq {q H pd k:ℕ} (hq:q=1∨q=2) (hH:H≤42*q) (hd:pd≤8061):
  q*(3399+2*(pd-k))≤551328741*q-H+1:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugt {q H d:ℕ} (hq:q=1∨q=2) (hH:H≤42*q)
  (h1:d≤551328741*q+3400*H):d≤551471541*q:=by
 rcases hq with rfl | rfl<;>omega
private theorem ugk {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
  Fintype.card (GradedSlots w W₁ s q T J d h₀) =
  Fintype.card (GradedSlots w W₂ s q T J d h₀):=by cases h;rfl
private theorem ugx {n b:ℕ} (a:Fin n→ℕ) (s v J T:ℕ)
  (same: ∀j,a j=b):
  (∑j,Fintype.card (ubo.Tests (a j) s v J T)) =
  n*Fintype.card (ubo.Tests b s v J T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
theorem ugZ {u₀ u₁:I→K} {q:ℕ} (hq:q=1∨q=2)
  (f:Model u₀ u₁ q) (window:ResidualWindow f)
  (kcap: ∀ i,f.k i≤3) (hi:f.WF≤5664000) (n3:(three f).card≤91857)
  (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
  (S:Finset K) (P:K→K[X]) (Az:K→Finset I)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<80501)
  (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
  FamilyPayment u₀ u₁ q S P Az (5936200000000000000*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=551328741*q
 have height:H≤42*q:=window.height
 have hT:H≤T:=hT_aux hq height
 have hseed:h+5*q≤H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q≤H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 have hexc:(excTwo f).card≤275570:=by
  have hc:=window.charge
  unfold uc1.charge at hc
  rw[ue9]
  exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
 obtain ⟨part,h3⟩:=ugn f kcap
 have hW_eq:(weight f:ℤ)=affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight;have hA:A=1476980:=rfl
  rw[hA,h3,ud4];exact uf1 (regular f).card _ _ _ _ part
 have roomS:1048575*(15505+3400)+3400*d.natDegree≤weight f:=by
  have:=pass.1;rw[← hW_eq] at this;exact_mod_cast this
 have hWF_le:f.WF≤weight f:=by
  unfold weight;have hA:A=1476980:=rfl;rw[hA]
  exact ugy hi
 have roomC:1048575*(15505+3400-5)+3399*d.natDegree≤weight f-f.WF:=by
  have:=pass.2.1;rw[← hW_eq] at this
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le];linarith only[this]
 have sr:q*(15505+3400)+h*3400≤T+1:=ugw hq height hseed
 have cr:q*(15505+3400-5)+h*3399≤T-H+1:=ugv hq height hseed
 have lowG:rectangleDimension 1048575 (weight f) 3400 q T 15505 d.natDegree h 1 ≤
   2*(Fintype.card (GradedSlots wY (weight f) 3400 q T 15505 d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f) 3400 q T 15505 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (weight f-f.WF) 3399 q (T-H) 15501 d.natDegree h):ℤ) ≤
   rectangleDimension 1048575 (weight f-f.WF) 3399 q (T-H) 15501 d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (weight f-f.WF) 3399 q (T-H) 15501 d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:rectangleDimension 1048575 (weight f) 3400 q T 15505 d.natDegree h 1=sourcePart q h (weight f) d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufc]
  dsimp only[sourcePart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have ce:rectangleDimension 1048575 (weight f-f.WF) 3399 q (T-H) 15501 d.natDegree h 2=cofactorPart q H h (weight f) f.WF d.natDegree:=by
  rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by decide),ufa,
   Nat.cast_sub hWF_le,Nat.cast_sub hT]
  dsimp only[cofactorPart,T,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
  push_cast;ring
 have pos:=ugr q H h hq hlo height hseed _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):localCost q T H (primaryDepth f i) (f.k i) =
   (Fintype.card (Seeds (primaryDepth f i) 3400 q T):ℤ) -
    Fintype.card (Seeds (primaryDepth f i-f.k i) 3399 q (T-H)):=by
  have hd:=depth_le f i
  have r1:q*(3400+2*primaryDepth f i)≤T+1:=ugp hq hd
  have r2:q*(3399+2*(primaryDepth f i-f.k i))≤T-H+1:=ugq hq height hd
  have a:=udb (primaryDepth f i) 3400 q T r1
  have b:=udb (primaryDepth f i-f.k i) 3399 q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (weight f-f.WF) 3399 q (T-H) 15501 d.natDegree h 2 +
   2*((∑ i,localCost q T H (primaryDepth f i) (f.k i)) +
    ((regular f).card:ℤ)*(feeRows 6760 3400 1560 15505)*((T:ℤ)+3400*H+1) +
    (exceptionalCount f:ℤ)*(6802*((T:ℤ)+1)+64299306*H)) <
   rectangleDimension 1048575 (weight f) 3400 q T 15505 d.natDegree h 1:=by
  rw[se,ce,ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[← hW_eq,← hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:(Fintype.card (ubo.Tests 6760 3400 1560 15505 (T+3400*H)):ℤ) =
   (feeRows 6760 3400 1560 15505:ℤ)*((T:ℤ)+3400*H+1):=by
  rw[ubo.card_tests 6760 3400 1560 15505 _ (by decide) (by decide)]
  norm_num[uf4.regularCost,feeRows]
 have td:=(tail_debt (excTwo f).card T H hT).trans_eq (by rw[ud4])
 have num_surp:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 3400 q T)) +
    (regular f).card*Fintype.card (ubo.Tests 6760 3400 1560 15505 (T+3400*H)) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) 3400 18905 T H (fun _=> 1)) +
    Fintype.card (GradedSlots wY (weight f-f.WF) 3399 q (T-H) 15501 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 3400 q T 15505 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 3399 q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 3400 18905 T H (fun _=> 1) (fun _=> 2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 obtain ⟨e,emem,eonto⟩:=uex (excTwo f)
 choose L Ln Lb Lf using fun i=> exc_tail f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=ueH f (r j) (rmem j)
 have num_full:
   (∑ i,Fintype.card (Seeds (primaryDepth f i) 3400 q T)) +
    (∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 3400 1560 15505 (T+3400*H))) +
    Fintype.card (ExceptionalRows (Fin (excTwo f).card) 3400 18905 T H (fun _=> 1)) +
    Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 3399 q (T-mixed q f.F) 15501 d.natDegree h) <
   Fintype.card (GradedSlots wY (weight f) 3400 q T 15505 d.natDegree h) +
    (∑ i,Fintype.card (Seeds (primaryDepth f i-f.k i) 3399 q (T-H))) +
    Fintype.card (ExceptionalColumns (Fin (excTwo f).card) 3400 18905 T H (fun _=> 1) (fun _=> 2)):=by
  have tc:(∑ j,Fintype.card (ubo.Tests (primaryDepth f (r j)) 3400 1560 15505 (T+3400*H))) =
    (regular f).card*Fintype.card (ubo.Tests 6760 3400 1560 15505 (T+3400*H)):=by
   exact ugx (fun j=> primaryDepth f (r j)) _ _ _ _ (fun j=> (facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (weight f-wdeg wY f.F) 3399 q (T-mixed q f.F) 15501 d.natDegree h) =
    Fintype.card (GradedSlots wY (weight f-f.WF) 3399 q (T-H) 15501 d.natDegree h):=
   ugk (congrArg (weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i∧(1560:ℕ)=1560:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:missDepth f i≠0):
   (∃ j,r j=i∧1560=missDepth f i)∨(∃ j,e j=i∧1=missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=upP
  (J:=15505) (JB:=18905) (by decide:1<wY) (by decide) hT (Or.inr (by decide))
  BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) 1560 f.k (primaryDepth f) (missDepth f)
  (fun _=> 1560) (fun _=> 1) (fun _=> 3) cover mark f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant
  f.fw.le f.lower f.quartic f.ord f.degree f.lifted f.exactOrd (ubx.ugF u₀ u₁ q)
  d red.1 red.2.1 cd (fun j=> (facts j).1) (fun j=> (facts j).2.1)
  L (fun _=> 2) (fun _=> by decide) Ln (fun _=> by decide) Lb Lf num_full
 have rcard:(regular f).card≤2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card≤2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree≤551471541*q:=fun j a=>
  ugt hq height (sc j a)
 have hcharge:(excTwo f).card+3*(three f).card≤275570:=by
  rw[ue9,h3]
  have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold uc1.charge at ch
  omega
 have qw:ubm Q wY≤31291866003:=ufw hi hcharge wt
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[← dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree≤wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (ubu f.F z) (P z)=0:=by
   rw[← dz.message,← dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,← dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A≤(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
   (ugs f (Az z) many (forced z hzS))
 have deficit (z:K) (hz:z∈S \ E):
   (ubm Q wY:ℤ) -
    (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
    2*(5200:ℤ)*((Az z).card-(A:ℤ))≤274251140:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact ufv kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=5936200000000000000*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q 5200 29105 (551471541*q) 31291866003 274251140
   (priceWitness q) (priced q hq) proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=> S \ E,fun _=> cost,fun _=> Finset.sdiff_subset, ?_,fun _=> ticket, ?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end ProximityPrize.SubmissionBinaryLower.uAQb
end
