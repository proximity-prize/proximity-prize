import ProximityPrize.SubmissionBinaryLower.PackOfFourthVAB47
import ProximityPrize.SubmissionBinaryLower.PayD53
import ProximityPrize.SubmissionBinaryLower.FourthJetMint49

/- Shared definitions for the marked-fibre proof and the pole estimates. -/
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6407Prefix B6407Prefix.N47 B6407NativePlace
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}
namespace B6407NativePlace.Fourth47
namespace Family47
def liftH (D:KerD45Data) (B C:K[X]):=
 D.gj 2*B^4+D.gj 1*B^2*C^2+D.gj 0*C^4
def liftF (D:KerD45Data) (B C:K[X]):=
 Mi D 0*C^5+Mi D 1*B^2*C^3+Mi D 2*B^4*C+
  (D.gj 0).derivative*B*C^4+(D.gj 1).derivative*B^3*C^2+(D.gj 2).derivative*B^5
def liftC (D:KerD45Data) (B C:K[X]):=
 C*liftF D B C+(B.derivative*C+B*C.derivative)*liftH D B C

end Family47
namespace Projective47
local notation "L₀" => AlgebraicClosure K
def zmap (x:L₀):K[X] →+* L₀:=(evalRingHom x).comp (mapRingHom N47.ι)
theorem zapply (x:L₀) (p:K[X]):zmap x p=(p.map N47.ι).eval x :=rfl
theorem zcop (p q:K[X]):IsCoprime p q↔∀x:L₀,zmap x p≠0∨zmap x q≠0:=by
 rw[Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L₀]
 simp only[aeval_def,eval₂_eq_eval_map,zapply]

end Projective47
noncomputable def fitsProjective47 (D:KerD45Data) (P Q T:K[X]):Finset I :=
 Finset.univ.filter fun i=> T.eval (BinaryIRSProfile.domain i)≠0 ∧
  P.eval (BinaryIRSProfile.domain i)=D.y i*Q.eval (BinaryIRSProfile.domain i)

end B6407NativePlace.Fourth47
open B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
open B6407NativePlace.Fourth47.Projective47 (zcop zmap zapply)
namespace B6407Prefix.Sphere47
noncomputable def flag (p:Prop):=if p then (1:ℕ) else 0
noncomputable abbrev resultant47 (D:KerD45Data):=resultant (f D) (h D) 5 4
def Power52 (D:KerD45Data) (t g:K[X]):Prop:=
 IsCoprime g g.derivative ∧
 t^19*g^6∣D.ResY∧∀i:I,D.k i=1→ t.eval (BinaryIRSProfile.domain i)=0→
  t^19*g^6*(X-C (BinaryIRSProfile.domain i))^6∣D.ResY
structure Graph47 (D:KerD45Data) (U:Finset K) (P S:K→ K[X]) (r t u g:K[X]) (ix loss:ℕ):Prop where
 rn:r≠0
 tn:t≠0
 un:u≠0
 gn:g≠0
 ur:u∣r^98000
 gt:g∣t
 rt:IsCoprime r t
 rc:IsCoprime r Ndom
 clear:∀ i:I,2≤ D.k i→ t.eval (BinaryIRSProfile.domain i)≠0
 res:r^20*u^9∣D.ResY
 trs:Power52 D t g
 gc:g∣D.gj 0
 base:∀y∈U,S y≠0∧(S y).natDegree≤ r.natDegree ∧
  IsCoprime (S y) Ndom∧IsCoprime (S y) (D.gj 2)∧IsCoprime (S y) t∧IsCoprime (S y) r
 cop:∀y∈U,IsCoprime (P y) (S y)
 deg:∀y∈U,(P y).natDegree≤1048575+(S y).natDegree+t.natDegree+ix
 graph:∀y∈U,liftC D (P y) (S y*t)=0∧liftH D (P y) (S y*t)≠0
 rm:∀y∈U,∃M:K[X],liftH D (P y) (S y*t)=r^4*u*M∧IsCoprime M r
 tm:∀y∈U,∃M:K[X],liftH D (P y) (S y*t)=t^4*g*M∧IsCoprime M t
 many:∀y∈U,1479061≤(fitsProjective47 D (P y) (S y*t) t).card+loss
 pair:∀y∈U,∀z∈U,y≠z→
  P y*S z+P z*S y≠0∧r∣P y*S z+P z*S y
theorem grid_unit47 {p:K[X]} (h:IsCoprime p Ndom) (i:I) :
  p.eval (BinaryIRSProfile.domain i)≠0:=by
 obtain ⟨a,b,e⟩:=h
 have v:=congrArg (fun q:K[X]=>q.eval (BinaryIRSProfile.domain i)) e
 intro z
 have l:Ndom.eval (BinaryIRSProfile.domain i)=0:=by exact B6407ExteriorNative.locator_root i
 simp[z,l] at v
structure Slot47 where
 d:Deck L
 live:K→ Prop
 word:K→ L[X]
namespace Slot47
noncomputable section
variable (a:Slot47)
def scored (i:K) (k:List L):Prop:=a.live i∧keyMatches k (a.word i)
def value (i:K) (k:List L):ℤ :=
 (if a.scored i k then 100000 else 0)-(a.d.wt k:ℤ)
def credit (i:K):ℕ:=if a.live i then a.d.reward (a.word i) else 0
def both (i j:K):=a.d.keys.filter fun k=>a.scored i k∧a.scored j k
def cnt (i j:K):=(a.both i j).card
theorem self (i:K):a.cnt i i=if a.live i then a.d.count (a.word i) else 0:=by
 unfold cnt both Deck.count
 rw[Finset.card_filter]
 by_cases q:a.live i<;>simp[scored,q]

end
end Slot47
variable {U:Finset K} {P S:K→ K[X]} {r t u g:K[X]} {ix loss:ℕ}
namespace Graph47
variable (a:Graph47 D U P S r t u g ix loss)
section
def q (t:K[X]) (S:K→ K[X]) (j:K):=S j*t
def hval (D:KerD45Data) (P S:K→ K[X]) (t:K[X]) (j:K):=liftH D (P j) (S j*t)
def dif (P S:K→ K[X]) (i j:K):=P i*S j+P j*S i
def cover (S:K→ K[X]) (t:K[X]) (ix:ℕ) (j:K):=(S j).natDegree+t.natDegree+ix
def width (S:K→ K[X]) (t:K[X]) (ix:ℕ) (i j:K):=
 1048575+(S i).natDegree+(S j).natDegree+t.natDegree+ix
def ord (v:L) (p:K[X]):=rootMultiplicity v (p.map ι)
def getFit (D:KerD45Data) (P S:K→ K[X]) (t:K[X]) (j:K) (i:I):=
 flag (i∈fitsProjective47 D (P j) (S j*t) t)
theorem mapped {p:K[X]} (pn:p≠0):p.map ι≠0:=(Polynomial.map_ne_zero_iff ι.injective).mpr pn
theorem ord_add (v:L) {p q:K[X]} (n:p*q≠0):ord v (p*q)=ord v p+ord v q:=by
 have m:=mapped n
 unfold ord
 rw[Polynomial.map_mul] at m ⊢
 exact rootMultiplicity_mul m
theorem ord_pow (v:L) {p:K[X]} (pn:p≠0) (k:ℕ):ord v (p^k)=k*ord v p:=by
 induction k with
 | zero => simp[ord]
 | succ k ih =>
  rw[pow_succ,ord_add v (mul_ne_zero (pow_ne_zero _ pn) pn),ih,Nat.succ_mul]
theorem ord_zero {v:L} {p:K[X]} (h:zmap v p≠0):ord v p=0:=rootMultiplicity_eq_zero h
theorem ord_dvd (v:L) {p q:K[X]} (qn:q≠0) (d:p∣q):ord v p≤ ord v q:=by
 obtain ⟨k,rfl⟩:=d
 rw[ord_add v qn]
 omega
include a
theorem qn {j:K} (hj:j∈U):q t S j≠0:=mul_ne_zero (a.base j hj).1 a.tn
theorem hn {j:K} (hj:j∈U):hval D P S t j≠0:=(a.graph j hj).2
theorem dn {i j:K} (hi:i∈U) (hj:j∈U) (ne:i≠j):dif P S i j≠0:=(a.pair i hi j hj ne).1
theorem pole (v:L) (tt:zmap v t≠0) (i:K) (hi:i∈U) (e:zmap v (S i*t)=0) :
  ord v (hval D P S t i)=0:=by
 have sm:zmap v (S i)=0:=(mul_eq_zero.mp ((map_mul _ _ _).symm.trans e)).resolve_right tt
 have sn:=(zcop _ _).mp (a.cop i hi) v
 have pn:=sn.resolve_right (not_not.mpr sm)
 have an:=((zcop _ _).mp (a.base i hi).2.2.2.1 v).resolve_left (not_not.mpr sm)
 apply ord_zero
 unfold hval liftH
 simp only[map_add,map_mul,map_pow] at e ⊢
 simp[sm,pn,an]

end
theorem re73 (D : KerD45Data) (v : L) : rootMultiplicity v (resultant47 D) = ord v D.ResY  := by
 unfold resultant47 ord h f
 rw[resultant_map_map]
 rfl
def Eligible73 (D : KerD45Data) (v : L) : Prop :=
  ∀ {U : Finset K} {P S : K → K[X]} {r t u g : K[X]} {ix loss : ℕ},
    Graph47 D U P S r t u g ix loss → ChartNative47 D →
    ord v r = 0 → ord v (t^2*u) = 0 →
    ∃ (d : Slot47) (hit : K → ℕ) (grid : ℕ),
      ((grid = 0 ∧ (¬ ∃ j : I, v = x j) ∧ ∀ i, hit i = 0) ∨
       (grid = 1 ∧ ∃ j : I, v = x j ∧ D.k j = 2 ∧
        hit = (fun i => getFit D P S t i j) ∧
        [y D j] ∈ d.d.keys ∧ d.d.wt [y D j] = 70500 ∧
        ∀ i ∈ U, d.scored i [y D j] ↔ hit i = 1)) ∧
      d.d.cost + 200000000 ≤
        100000000 * rootMultiplicity v (resultant47 D) + 3870250000 * grid ∧
      (∀ i ∈ U, 10000 * ord v (hval D P S t i) + 40500 * hit i ≤ d.credit i ∧
        d.cnt i i + 2 * hit i ≤ ord v (hval D P S t i)) ∧
      (∀ i ∈ U, ∀ j ∈ U, i ≠ j → d.cnt i j ≤ ord v (dif P S i j))

def Guard73 (D : KerD45Data) (r pole : K[X]) (v : L) : Prop :=
  ord v r = 0 ∧ ord v pole = 0 ∧ 0 < rootMultiplicity v (resultant47 D) ∧ Eligible73 D v

def refund73 (D : KerD45Data) (r pole : K[X]) (v : L) : ℕ :=
  max (refund49 D r pole v) (if Guard73 D r pole v then 10 else 0)

def rebate73 (D : KerD45Data) (r pole : K[X]) : ℕ :=
  ∑ v ∈ (D.ResY.map ι).roots.toFinset, refund73 D r pole v


-- These also give the units before any refund comparison.
include a in
theorem grid_units73 (j : I) (two : D.k j = 2) :
    ord (x j) r = 0 ∧ ord (x j) (t^2*u) = 0 := by
  have nz (p : K[X]) (h : p.eval (BinaryIRSProfile.domain j) ≠ 0) : zmap (x j) p ≠ 0 := by
    rw [show zmap (x j) p = ι (p.eval (BinaryIRSProfile.domain j)) from eval_map_apply ι _]
    exact (map_ne_zero_iff ι ι.injective).mpr h
  have hr:=ord_zero (nz r (grid_unit47 a.rc j))
  have ht:=ord_zero (nz t (a.clear j two.ge))
  have hu:=ord_dvd (x j) (pow_ne_zero _ a.rn) a.ur
  rw [ord_pow _ a.rn,hr] at hu
  rw [ord_add _ (mul_ne_zero (pow_ne_zero _ a.tn) a.un),ord_pow _ a.tn]
  omega

include a in
theorem outside_units73 {v : L} (small : rootMultiplicity v (resultant47 D) < 19) :
    ord v r = 0 ∧ ord v (t^2*u) = 0 := by
  rw [re73] at small
  have h := ord_dvd v D.ResY_ne_zero a.res
  have k := ord_dvd v D.ResY_ne_zero a.trs.2.1
  rw [ord_add v (mul_ne_zero (pow_ne_zero _ a.rn) (pow_ne_zero _ a.un)),
    ord_pow v a.rn,ord_pow v a.un] at h
  rw [ord_add v (mul_ne_zero (pow_ne_zero _ a.tn) (pow_ne_zero _ a.gn)),
    ord_pow v a.tn,ord_pow v a.gn] at k
  have u0 := ord_dvd v (pow_ne_zero _ a.rn) a.ur
  rw [ord_pow v a.rn] at u0
  rw [ord_add v (mul_ne_zero (pow_ne_zero _ a.tn) a.un),ord_pow v a.tn]
  omega


end Graph47
end B6407Prefix.Sphere47
end
end ProximityPrize.SubmissionBinaryLower
