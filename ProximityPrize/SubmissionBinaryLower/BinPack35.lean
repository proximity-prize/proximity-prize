import ProximityPrize.SubmissionBinaryLower.Root67
import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalJetRank9144
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucw
open Polynomial ubl
local notation (priority := high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
section
def low4:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594]
def high4:List BF64:=[elt 18433010755362860723,elt 8556972696170984457,elt 11821946058436123297,elt 9987272087023918810,elt 17238781532404800204,elt 17990884516848347489,elt 8837484785089110965,elt 10809624825448730369,elt 1068195326101411974,elt 4451690038215092448,elt 9456366901015734698,elt 18254965420506210029,elt 14757212915094548533,elt 6239528568338144328,elt 11631134180490856360,1]
private theorem uDJq:row21=plus low4 (shift 6 high4):=by decide +kernel
theorem split4:Ndom=linear emb low4+(linear emb high4)^(2^6):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,uDJq,lplus,lshift,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
end
end ProximityPrize.SubmissionBinaryLower.ucw

namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ucw
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl ubY ucB ubQ ube
open scoped Classical BigOperators
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
/-- In the middle degree interval at height sixteen, the first cut leaves
    space for a second interpolation on the same set of common roots. -/
theorem uD2d (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^4)) (ed:B.den=e^(2^4))
  (num:2^4*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  (U.natDegree:ℤ)≤18560 ∨ 27000≤(U.natDegree:ℤ) ∨
   4*Mass (A.secondG B) U sites≤3*(U.natDegree:ℤ):=by
 intro U
 obtain ⟨S,a,f,dy,sep,_,bound⟩:=urb A B 4 J e jn en gd ed num sites low4 high4 32768
   (by decide) (udv emb low4 5 (by decide) (by decide +kernel)) ucw.split4
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 by_cases small:S.U.natDegree≤18560
 ·left;omega
 right
 by_cases large:27000≤S.U.natDegree
 ·left;omega
 right
 have top:S.U.natDegree=max (64*S.e.natDegree+32) (64*a.natDegree):=f.top
 have hd:(linear emb high4).natDegree=32768:=udv emb high4 15 (by decide) (by decide +kernel)
 let M:=(34034+S.U.natDegree)/3
 have first:=f.u1E hd 1 422 1266 3 M (by omega) (.inl ⟨by omega,by omega⟩)
    (by decide) (by decide) (by unfold M;omega) (by decide)
 let B0:=(33768+45*S.U.natDegree)/64
 have second:=f.ujm sep hd (f.witness first) 422 1000 45 64 B0 (by omega)
    (by unfold M;omega) (by unfold B0;omega) (by decide) (by decide)
    (by unfold B0;omega) (by decide)
 have pay:=bound B0 second
 unfold B0 at pay
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucG
end
section
section ProofsTwoBand69
set_option maxHeartbeats 1200000
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
variable {F : Type} [Field F] {S:Source F} {P D:ℕ} {h l p:F[X]}

private theorem uBF9 {b T k d:ℕ} (hk:k<T)
  (x y:Fin (b+1) × Fin (k+1))
  (e:d+x.1.val*T+x.2.val=d+y.1.val*T+y.2.val) : x=y:=by
 have v : x.1.val=y.1.val := by
  rcases lt_trichotomy x.1.val y.1.val with z|z|z
  ·have u:=Nat.mul_le_mul_right T (show x.1.val+1≤y.1.val from z)
   rw[Nat.add_mul,one_mul] at u
   omega
  ·exact z
  ·have u:=Nat.mul_le_mul_right T (show y.1.val+1≤x.1.val from z)
   rw[Nat.add_mul,one_mul] at u
   omega
 rw[v] at e
 exact Prod.ext (Fin.ext v) (Fin.ext (by omega))

private theorem uBF7 {b T k u d D:ℕ} (hu:T+u<D) (hk:b≤1 ∨ D+k<2*T)
  (x:Fin (b+1) × Fin (u+1)) (y:Fin (b+1) × Fin (k+1)) :
  d+x.1.val*T+x.2.val≠d+D+y.1.val*T+y.2.val:=by
 intro e
 by_cases z:x.1.val≤y.1.val+1
 ·have r:=Nat.mul_le_mul_right T z
  rw[Nat.add_mul,one_mul] at r
  omega
 have r:=Nat.mul_le_mul_right T (show y.1.val+2≤x.1.val by omega)
 rw[Nat.add_mul] at r
 omega

/-- On the lower row, the denominator costs just twice its degree.
Using the unspent degree for additional shifts increases the interpolation dimension. -/
theorem Frame.uDy9 (f:Frame S P D h l p) {d c T:ℕ}
 (ed:S.e.natDegree=d) (yd:S.U.natDegree=P*d+T)
 (hd:h.natDegree=D) (hn:h≠0) (cc:max d p.natDegree≤c)
 (b u k r M:ℕ) (pos:0<r) (low:r≤P)
 (pay:d+u≤c+k) (uu:u<T) (ku:k<T) (hu:T+u<D) (hk:b≤1 ∨ D+k<2*T)
 (high:D+b*(P*d+T)+k<(M+1)*r)
 (count:(c+k+1)*r<(b+1)*(u+1)+(b+1)*(k+1)) : Cut S M:=by
 obtain ⟨_,v⟩:=f.axes ed yd (le_refl _)
 rw[←ed] at cc
 have e0:Packed S 1 0 S.e.natDegree (1:F[X]):=by
  refine ⟨here S.e,here_deg S.e,?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c h:=by
  refine ⟨here S.e*C h-here p,?_,?_⟩
  ·apply (natDegree_sub_le _ _).trans
   apply le_trans _ cc
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C h).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination hJ
 have tiny:Offers S 1 0 d 0:=⟨1,one_ne_zero,natDegree_one,ed ▸ e0⟩
 have big:Offers S 1 0 c D:=⟨h,hn,hd,e1⟩
 let RowX := Fin (b+1) × Fin (u+1)
 let RowY := Fin (b+1) × Fin (k+1)
 let degX (x:RowX) := b*(P*d)+x.1.val*T+x.2.val
 let degY (y:RowY) := b*(P*d)+D+y.1.val*T+y.2.val
 let deg : RowX ⊕ RowY → ℕ := Sum.elim degX degY
 have offer (i:RowX ⊕ RowY) : Offers S (1+b*0) (0+b*P) (c+k) (deg i) := by
  cases i with
  | inl x =>
    have z:=((tiny.mul (v.mix b x.1)).shift x.2.val)
    simp only[Nat.mul_zero,Nat.add_zero] at z
    simp only[zero_add] at z
    simp only[deg,Sum.elim_inl,degX,Nat.mul_zero,Nat.add_zero]
    rw[zero_add];apply z.raise;omega
  | inr y =>
    have z:=((big.mul (v.mix b y.1)).shift y.2.val)
    have e:D+(b*(P*d)+y.1.val*T)=b*(P*d)+D+y.1.val*T:=by omega
    rw[e] at z
    simp only[deg,Sum.elim_inr,degY]
    apply z.raise
    simp only[Nat.mul_zero,Nat.add_zero]
    omega
 apply schedule deg offer r M pos (by rw[f.len];exact low)
 ·rintro (x|x) (y|y) e
  ·exact congrArg Sum.inl (uBF9 (d:=b*(P*d)) uu x y e)
  ·exact False.elim (uBF7 (d:=b*(P*d)) hu hk x y e)
  ·exact False.elim (uBF7 (d:=b*(P*d)) hu hk y x e.symm)
  ·exact congrArg Sum.inr (uBF9 (d:=b*(P*d)+D) ku x y e)
 ·rw[Nat.mul_add b] at high
  rintro (x|x)
  ·have := Nat.mul_le_mul_right T (show x.1.val≤b by omega)
   change b*(P*d)+x.1.val*T+x.2.val<_
   omega
  ·have := Nat.mul_le_mul_right T (show x.1.val≤b by omega)
   change b*(P*d)+D+x.1.val*T+x.2.val<_
   omega
 ·simpa only[RowX,RowY,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using count

end ProximityPrize.SubmissionBinaryLower.ucG
end ProofsTwoBand69

section ProofsShiftLayer70
section UnitJointLayer70
set_option maxHeartbeats 5400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K} {P D:ℕ} {h l p:K[X]}

/- Only the roots of U missed by a previous witness are needed to
   separate the coefficients in the next layer. -/
theorem uABo (f:Frame S P D h l p) (sep:S.U.Separable)
    {M k:ℕ} (w:Witness S M) (room:M+k<S.U.natDegree)
    {b:K[X]} (db:b.natDegree≤k) (div:S.U∣S.J*b):b=0:=by
 by_contra bn
 obtain ⟨r,rp,q,qn,dq,vq⟩:=w
 let R:=(S.U.map jK).roots.toFinset
 have card:R.card=S.U.natDegree:=by
  unfold R
  rw[Multiset.toFinset_card_of_nodup (nodup_roots sep.map),
    ←(IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_map]
 have nU:S.U.map jK≠0:=map_ne_zero f.un
 have mdiv:S.U.map jK∣S.J.map jK*b.map jK:=by
  obtain ⟨a,ha⟩:=div
  exact ⟨a.map jK,by rw[←Polynomial.map_mul,ha,Polynomial.map_mul]⟩
 have bq:q*(b.map jK)^r≠0:=mul_ne_zero qn (pow_ne_zero _ (map_ne_zero bn))
 have lb (x:L) (hx:x∈R):r≤rootMultiplicity x (q*(b.map jK)^r):=by
  have ux: (S.U.map jK).eval x=0:=(mem_roots nU).mp (Multiset.mem_toFinset.mp hx)
  have hprod:(S.J.map jK).eval x*(b.map jK).eval x=0:=by
   obtain ⟨c,ce⟩:=mdiv
   rw[←eval_mul,ce,eval_mul,ux,zero_mul]
  apply (le_rootMultiplicity_iff bq).mpr
  rcases mul_eq_zero.mp hprod with hJ|hb
  ·exact dvd_mul_of_dvd_left ((le_rootMultiplicity_iff qn).mp (vq x hJ ux)) _
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hb) _) _
 have high:∑ _x∈R,r≤(q*(b.map jK)^r).natDegree:=
  (Finset.sum_le_sum lb).trans (sum_rootMultiplicity_le_natDegree _)
 rw[Finset.sum_const,smul_eq_mul,card] at high
 have bd:=(natDegree_mul_le (p:=q) (q:=(b.map jK)^r))
 rw[natDegree_pow,natDegree_map] at bd
 have sl: (M+1+k)*r≤S.U.natDegree*r:=Nat.mul_le_mul_right r (by omega)
 rw[add_mul (M+1),mul_comm k r] at sl
 have:=Nat.mul_le_mul_left r db
 omega

private theorem uDKv (f:Frame S P D h l p)
    {B k c l₀:ℕ} (lowCost:S.e.natDegree+l₀≤c+k) (drop:∀ b:K[X], b.natDegree≤k → S.U∣S.J*b → b=0)
    (cc:max S.e.natDegree p.natDegree≤c) (cheap:c+k≤B)
    (no:¬Witness S B) {a b:K[X]} (da:a.natDegree≤l₀) (db:b.natDegree≤k)
    (div:S.U∣a+h*b):a=0∧b=0:=by
 have eq:S.e*a-p*b=S.e*(a+h*b)-S.J*b:=by rw[f.ej];ring
 have short:S.e*a-p*b=0:=by
  by_contra ne
  apply no
  apply f.witness
  refine ⟨1,by decide,_,ne,?_,?_⟩
  ·rw[Nat.mul_one]
   exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le
     (natDegree_mul_le.trans (((Nat.add_le_add le_rfl da).trans lowCost).trans cheap))
     (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_right _ _).trans cc) db).trans cheap))))
  intro R _ _ σ x y nil hJ hU _
  rw[pow_one] at nil
  rw[nil,add_zero,eq]
  obtain ⟨z,hz⟩:=div
  rw[hz]
  change (S.e*(S.U*z)-S.J*b).eval₂ σ x=_
  rw[eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,hJ,hU,zero_mul,zero_mul,mul_zero,sub_zero]
 have zero:b=0:=by
  apply drop b db
  rw[←sub_eq_zero.mp (eq.symm.trans short)]
  exact dvd_mul_of_dvd_right div _
 rw[zero,mul_zero,sub_zero] at short
 exact ⟨(mul_eq_zero.mp short).resolve_left f.en,zero⟩

/-- The lower polynomial can be longer because it is multiplied by the
denominator. Only the upper shift range must fit the remaining roots. -/
theorem Frame.u7a (f:Frame S P D h l p)
    (hd:h.natDegree=D) (c l₀ k n r B:ℕ) (cap:S.e.natDegree+l₀≤c+k) (deg:l₀≤D+k)
    (drop:∀ b:K[X], b.natDegree≤k → S.U∣S.J*b → b=0)
    (cc:max S.e.natDegree p.natDegree≤c)
    (cheap:c+k≤B) (pos:0<r) (low:r≤P)
    (high:D+k+n*S.U.natDegree<(B+1)*r)
    (count:(c+k+1)*r<(n+1)*(l₀+1+(k+1))):Witness S B:=by
 by_contra no
 have e0:Packed S 1 0 S.e.natDegree (1:K[X]):=by
  refine ⟨here S.e,here_deg S.e,?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c h:=by
  refine ⟨here S.e*C h-here p,?_,?_⟩
  ·apply (natDegree_sub_le _ _).trans
   apply le_trans _ cc
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C h).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination hJ
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e^S.ℓ).natDegree≤S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Fin (l₀+1) ⊕ Fin (k+1)
 let H:I→K[X]:=Sum.elim (fun i=> 1 * Polynomial.X^i.val) (fun i=>h*Polynomial.X^i.val)
 let R (z:Fin (n+1) × I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have hpack (i:I):Packed S 1 0 (c+k) (H i):=by
  rcases i with i|i
  ·exact (e0.shift i.val).raise (by omega)
  ·exact (e1.shift i.val).raise (by omega)
 have pk (z:Fin (n+1) × I):Packed S 1 (n*S.ℓ) (c+k) (R z):=by
  have p1:=hpack z.2
  have u:= (p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[←add_mul,Nat.add_sub_of_le (show z.1.val≤n by omega)] at u
  exact u
 have top (z:Fin (n+1) × I):(R z).natDegree≤D+k+n*S.U.natDegree:=by
  have dH (i:I):(H i).natDegree≤D+k:=by
   rcases i with i|i
   ·simp only[H,Sum.elim_inl,one_mul,natDegree_X_pow]
    omega
   ·apply natDegree_mul_le.trans
    rw[natDegree_X_pow,hd]
    omega
  have d1:=dH z.2
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add d1 ((Nat.add_le_add (Nat.mul_le_mul_left _ dv) le_rfl).trans ?_)
  rw[←add_mul,Nat.add_sub_of_le (show z.1.val≤n by omega)]
 have inj (u:Fin (n+1) × I→K) (ne:u≠0) :(∑ z,C (u z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (u (j,i))*H i
  have red (j:Fin (n+1)) (div:S.U∣W j):∀i,u (j,i)=0:=by
   let A₀:=row (fun z:Fin (l₀+1)=>u (j,Sum.inl z))
   let B₀:=row (fun z:Fin (k+1)=>u (j,Sum.inr z))
   have eq:W j=A₀+h*B₀:=by
    change (∑i:Fin (l₀+1) ⊕ Fin (k+1),C (u (j,i))*H i)=_
    rw[Fintype.sum_sum_type]
    simp only[H,Sum.elim_inl,Sum.elim_inr,one_mul,A₀,B₀,row,Finset.mul_sum]
    apply congrArg (_ + ·)
    apply Finset.sum_congr rfl
    intro i _
    ring
   rw[eq] at div
   obtain ⟨a,b⟩:=uDKv f cap drop cc cheap no (row_deg _) (row_deg _) div
   rintro (z|z)
   ·exact row_zero _ a z
   exact row_zero _ b z
  have pass (j) (d:S.U∣W j):W j=0:=by
   unfold W
   simp only[red j d,map_zero,zero_mul,Finset.sum_const_zero]
  intro zero
  have u0:(∑j:Fin (n+1),W j*v^j.val*S.U^(n-j.val))=0:=by
   rw[←zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  have z:=uk4.layers f.un f.redU n W pass u0
  apply ne
  funext ⟨j,i⟩
  exact red j (by rw[z];exact dvd_zero _) i
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1) × I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_sum] using count
 obtain ⟨g,gn,dg,hg⟩:=interpolateWith S R 1 (n*S.ℓ) (c+k) r _ pk top inj (by rwa[f.len]) nc
 exact no (f.witness ⟨r,pos,g,gn,dg.trans_lt high,hg⟩)

end
end ProximityPrize.SubmissionBinaryLower.ucG
end UnitJointLayer70
end ProofsShiftLayer70
end
section
section ProofsTAsymJet70
set_option maxHeartbeats 1800000
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] {S:Source F} {P D:ℕ} {h l p:F[X]}

/-- The constant row only needs degree deg(e) to clear its denominator.
Use longer coefficient polynomials there than on the row containing h. -/
private def rect70 (h u v:F[X]) (k:Bool → ℕ) (i:Σ b:Bool,Bool × Fin (k b+1)):F[X] :=
 pick h 1 i.1 * pick u v i.2.1 * Polynomial.X^i.2.2.val

private theorem uCOE {u v:F[X]} (k:Bool → ℕ) (hn:h≠0) (un:u≠0)
  (uc:IsCoprime u v) (dv:v.natDegree≤u.natDegree)
  (dk:∀ i,k i<u.natDegree) (du:u.natDegree+k false<h.natDegree)
  (w:(Σ b:Bool,Bool × Fin (k b+1)) → F) (ne:w≠0) :
  (∑ i,C (w i)*rect70 h u v k i)≠0:=by
 let r (i j:Bool):=row (fun t:Fin (k i+1)=>w ⟨i,j,t⟩)
 let q (i:Bool):=∑ j,pick u v j*r i j
 have top:(q false).natDegree<h.natDegree:=by
  apply lt_of_le_of_lt _ du
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact natDegree_mul_le.trans (Nat.add_le_add
   (by unfold pick;split;exact le_rfl;exact dv) (row_deg _))
 have eq:(∑ i,C (w i)*rect70 h u v k i)=∑ i,pick h 1 i*q i:=by
  rw[Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  unfold q
  rw[Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold r row
  rw[Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  unfold rect70
  ring
 rw[eq]
 intro z
 have qz:=pair_zero hn (isCoprime_one_right) q top z
 apply ne
 funext ⟨i,j,t⟩
 exact row_zero _ (pair_zero un uc (r i) ((row_deg _).trans_lt (dk i)) (qz i) j) t

theorem Frame.asym70 (f:Frame S P D h l p) (hd:h.natDegree=D) (c k0 k1 M:ℕ)
  (cc:max S.e.natDegree p.natDegree≤c) (dk:k0<S.U.natDegree)
  (du:S.U.natDegree+k0<D) (bound:S.e.natDegree+k0≤c+k1)
  (le:k1≤k0) (low:3≤P) (high:D+S.U.natDegree+k1<(M+1)*3)
  (count:(c+k1+1)*3<2*(k0+1)+2*(k1+1)):Cut S M:=by
 have hn:h≠0:=by intro z;rw[z,natDegree_zero] at hd;omega
 let k:Bool→ℕ:=fun b=>if b then k1 else k0
 let d:Bool→ℕ:=fun b=>if b then c else S.e.natDegree
 have e0:Packed S 1 0 S.e.natDegree (1:F[X]):=by
  refine ⟨here S.e,here_deg S.e,?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c h:=by
  refine ⟨here S.e*C h-here p,?_,?_⟩
  ·apply (natDegree_sub_le _ _).trans
   apply le_trans _ cc
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C h).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination hJ
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e^S.ℓ).natDegree≤S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega

 let R:=rect70 h S.U (S.e^S.ℓ) k
 have pk (z):Packed S 1 S.ℓ (c+k1) (R z):=by
  have a:Packed S 1 0 (d z.1) (pick h 1 z.1):=by
   cases z.1
   ·exact e0
   ·exact e1
  have b:Packed S 0 S.ℓ 0 (pick S.U (S.e^S.ℓ) z.2.1):=by unfold pick;split;exact pu;exact pv
  have bd:d z.1+k z.1≤c+k1:=by cases z.1;exact bound;exact le_rfl
  have t:=z.2.2.isLt
  simpa [R,rect70] using ((a.mul b).shift z.2.2.val).raise
   (show d z.1+0+z.2.2.val≤c+k1 by omega)
 have top (z):(R z).natDegree≤D+S.U.natDegree+k1:=by
  have b:(pick S.U (S.e^S.ℓ) z.2.1).natDegree≤S.U.natDegree:=by
   unfold pick;split;exact le_rfl;exact dv
  have a:(pick h 1 z.1).natDegree+k z.1≤D+k1:=by
   cases z.1 <;>simp [pick,k,hd] <;>omega
  apply natDegree_mul_le.trans
  have m:=natDegree_mul_le (p:=pick h 1 z.1) (q:=pick S.U (S.e^S.ℓ) z.2.1)
  rw[natDegree_X_pow]
  have t:=z.2.2.isLt
  omega
 have cnt:(c+k1+1)*3<Fintype.card (Σ b:Bool,Bool × Fin (k b+1)):=by
  simp [Fintype.card_sigma,Fintype.sum_bool,k];omega
 have sm:∀i,k i<S.U.natDegree:=by intro i;unfold k;split <;>omega
 obtain ⟨g,gn,dg,w⟩:=interpolateWith S R 1 S.ℓ (c+k1) 3 _ pk top
  (uCOE k hn f.un f.redU dv sm (by change _+k0<h.natDegree;omega)) (by rwa [f.len]) cnt
 exact ⟨3,by decide,g,gn,dg.trans_lt high,w⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG
section
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG
open ucw Polynomial ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
theorem uCRQ (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^3)) (ed:B.den=e^(2^3))
  (num:2^3*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  2097152≤34*(U.natDegree:ℤ)+4*(B.den.natDegree:ℤ) ∧ 59920≤U.natDegree ∨ (96*Mass (A.secondG B) U sites≤2097152+35*(U.natDegree:ℤ) ∧ 96*Mass (A.secondG B) U sites≤2097152+33*(U.natDegree:ℤ)+8*(B.den.natDegree:ℤ)):=by
 intro U
 obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 3 J e jn en gd ed num sites low3 high3 65536
  (by decide) (udv emb low3 4 (by decide) (by decide +kernel)) split3
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 have t:S.U.natDegree=max (32*S.e.natDegree+16) (32*a.natDegree):=f.top
 change B.den.natDegree=8*S.e.natDegree at dz
 by_cases hi:2097152≤34*S.U.natDegree+4*B.den.natDegree
 ·left;omega
 right
 have hd:(linear emb high3).natDegree=65536:=udv emb high3 16 (by decide) (by decide +kernel)
 let c:=S.U.natDegree/32
 let k0:=2*c+S.e.natDegree
 let k1:=c+2*S.e.natDegree
 let M:=(65536+S.U.natDegree+k1)/3
 have pos:=f.un
 have nz:0<S.U.natDegree:=by omega
 have cut:=f.asym70 hd c k0 k1 M
  (by unfold c;omega) (by unfold k0 c;omega) (by unfold k0 c;norm_num at dz;omega)
  (by unfold k0 k1;omega) (by unfold k0 k1 c;omega) (by decide)
  (by unfold M;omega) (by unfold k0 k1;omega)
 have v:=bound _ (f.witness cut)
 unfold M k1 c at v
 omega
end ProximityPrize.SubmissionBinaryLower.ucG
end
end ProofsTAsymJet70

section ProofsLevelU73
section UnitLevels67
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.ucG.A73
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

/-- Coefficients in one 32nd power block have exponents divisible by 32. -/
def Block (p:F[X]):Prop:=∃a:F[X],p=a^32
namespace Block
variable {u v:F[X]}
theorem deg (h:Block u):u.natDegree%32=0:=by
 obtain ⟨a,rfl⟩:=h
 rw[natDegree_pow]
 omega
theorem add (h:Block u) (g:Block v):Block (u+v):=by
 obtain ⟨a,rfl⟩:=h
 obtain ⟨b,rfl⟩:=g
 exact ⟨a+b,(add_pow_char_pow a b 2 5).symm⟩
theorem mul (h:Block u) (g:Block v):Block (u*v):=by
 obtain ⟨a,rfl⟩:=h
 obtain ⟨b,rfl⟩:=g
 exact ⟨a*b,(mul_pow a b 32).symm⟩
theorem sc [PerfectRing F 2] (h:Block u) (t:F):Block (C t*u):=by
 apply Block.mul _ h
 let z:=((frobeniusEquiv F 2).symm^[5]) t
 have dz:z^32=t:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 t 5
 exact ⟨C z,by rw[←map_pow,dz]⟩
end Block

structure Shape (l y:F[X]) where
 t : F[X]
 z : F[X]
 β : F
 γ : F
 δ : F
 q : F[X]
 dl : l.natDegree=16
 dy : y.natDegree=16
 dt : t.natDegree=8
 dz : z.natDegree=4
 dq : Block q
 qd : q.natDegree≤32
 low : l^2=t+C β*l+q
 high : y=C γ*l+C δ*t+z

theorem dom67 {p q:F[X]} (ne:p.natDegree≠q.natDegree) :
 (p+q).natDegree=max p.natDegree q.natDegree:=by
 rcases lt_or_gt_of_ne ne with lt|gt
 ·rw[natDegree_add_eq_right_of_natDegree_lt lt,max_eq_right lt.le]
 rw[natDegree_add_eq_left_of_natDegree_lt gt,max_eq_left gt.le]

variable {l y:F[X]} (s:Shape l y)
theorem u4i {a b c:F[X]} (ha:Block a) (hb:Block b) (hc:Block c) :
 let n:=a*s.t+b*l+c
 (a≠0→a.natDegree+8≤n.natDegree) ∧ (b≠0→b.natDegree+16≤n.natDegree) ∧
 c.natDegree≤n.natDegree ∧
 (n.natDegree%32=0 ∨ n.natDegree%32=8 ∨ n.natDegree%32=16):=by
 have dt:=s.dt
 have dl:=s.dl
 have da:=ha.deg
 have db:=hb.deg
 have dc:=hc.deg
 have nt:s.t≠0:=by intro eq;rw[eq,natDegree_zero] at dt;omega
 have nl:l≠0:=by intro eq;rw[eq,natDegree_zero] at dl;omega
 have step:(a*s.t+b*l).natDegree=max (a*s.t).natDegree (b*l).natDegree:=by
  by_cases za:a=0
  ·simp[za]
  by_cases zb:b=0
  ·simp[zb]
  apply dom67
  rw[natDegree_mul za nt,natDegree_mul zb nl]
  omega
 have at0:a=0 ∧ (a*s.t).natDegree=0 ∨ a≠0 ∧ (a*s.t).natDegree=a.natDegree+8:=by
  by_cases z:a=0
  ·exact Or.inl ⟨z,by simp[z]⟩
  exact Or.inr ⟨z,by rw[natDegree_mul z nt,dt]⟩
 have bt0:b=0 ∧ (b*l).natDegree=0 ∨ b≠0 ∧ (b*l).natDegree=b.natDegree+16:=by
  by_cases z:b=0
  ·exact Or.inl ⟨z,by simp[z]⟩
  exact Or.inr ⟨z,by rw[natDegree_mul z nl,dl]⟩
 dsimp only
 by_cases zero:a=0∧b=0
 ·simp [zero.1,zero.2,dc]
 have step2:(a*s.t+b*l+c).natDegree=max (a*s.t+b*l).natDegree c.natDegree:=by
  apply dom67
  rcases at0 with a0|a0 <;> obtain b0|b0:=bt0
  ·exact (zero ⟨a0.1,b0.1⟩).elim
  all_goals omega
 rw[step2,step]
 rcases at0 with a0|a0 <;> obtain b0|b0:=bt0
 all_goals
  refine ⟨?_,?_,by omega,?_⟩
  ·intro h;first| exact (h a0.1).elim | omega
  ·intro h;first| exact (h b0.1).elim | omega
  ·omega

def uok (s:Shape l y) (r:F[X]):Prop:=
 ∃a b c:F[X],Block a ∧ Block b ∧ Block c ∧ r=a*s.t+b*l+c

theorem uok.plus {s:Shape l y} {r v:F[X]}
 (h:uok s r) (g:uok s v):uok s (r+v):=by
 obtain ⟨a,b,c,ha,hb,hc,rfl⟩:=h
 obtain ⟨d,e,f,hd,he,hf,rfl⟩:=g
 exact ⟨a+d,b+e,c+f,ha.add hd,hb.add he,hc.add hf,by ring⟩

theorem uok.rest {s:Shape l y} {r:F[X]} (h:uok s r):
 r.natDegree%32=0 ∨ r.natDegree%32=8 ∨ r.natDegree%32=16:=by
 obtain ⟨a,b,c,ha,hb,hc,rfl⟩:=h
 exact (u4i s ha hb hc).2.2.2

variable [PerfectRing F 2]
theorem uAp0 {a:F[X]} (h:Block a):uok s (a*l^2):=by
 exact ⟨a,C s.β*a,a*s.q,h,h.sc _,h.mul s.dq,by rw[s.low];ring⟩

theorem u5Y (a b c:F[X]):
 let w:=a^32*l^2+b^32*l+c^32
 uok s w ∧ 32*a.natDegree≤w.natDegree ∧
 32*b.natDegree≤w.natDegree ∧ 32*c.natDegree≤w.natDegree+32 ∧
 (w=0→a=0∧b=0∧c=0):=by
 intro w
 let B:=C s.β*a^32+b^32
 let G:=a^32*s.q+c^32
 have ha:Block (a^32):=⟨a,rfl⟩
 have hb:Block B:=(ha.sc _).add ⟨b,rfl⟩
 have hg:Block G:=(ha.mul s.dq).add ⟨c,rfl⟩
 have eq:w=a^32*s.t+B*l+G:=by unfold w B G;rw[s.low];ring
 obtain ⟨ab,bb,gb,_⟩:=u4i s ha hb hg
 rw[←eq] at ab bb gb
 have da:(a^32).natDegree≤w.natDegree:=by
  by_cases z:a^32=0
  ·simp[z]
  exact le_trans (Nat.le_add_right _ _) (ab z)
 have db:B.natDegree≤w.natDegree:=by
  by_cases z:B=0
  ·simp[z]
  exact le_trans (Nat.le_add_right _ _) (bb z)
 have be:b^32=B-C s.β*a^32:=by unfold B;ring
 have ce:c^32=G-a^32*s.q:=by unfold G;ring
 refine ⟨⟨_,_,_,ha,hb,hg,eq⟩,by rwa[natDegree_pow] at da,?_,?_,?_⟩
 ·rw[←natDegree_pow,be]
  exact (natDegree_sub_le _ _).trans (max_le db ((natDegree_C_mul_le _ _).trans da))
 ·rw[←natDegree_pow,ce]
  exact (natDegree_sub_le _ _).trans (max_le (gb.trans (Nat.le_add_right _ _))
   (natDegree_mul_le.trans (Nat.add_le_add da s.qd)))
 intro zw
 have za:a^32=0:=by by_contra h;have:=ab h;rw[zw,natDegree_zero] at this;omega
 have zb:B=0:=by by_contra h;have:=bb h;rw[zw,natDegree_zero] at this;omega
 rw[za,zb,zero_mul,zero_mul,zero_add,zero_add] at eq
 rw[zb,za,mul_zero,sub_zero] at be
 rw[←eq,zw,za,zero_mul,sub_zero] at ce
 exact ⟨eq_zero_of_pow_eq_zero za,eq_zero_of_pow_eq_zero be,eq_zero_of_pow_eq_zero ce⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG.A73
end UnitLevels67

section UnitRoot67
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.ucG.A73
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

private theorem u3M (p q:F[X]):
 hasseDeriv 2 (p*q)=p*hasseDeriv 2 q+derivative p*derivative q+hasseDeriv 2 p*q:=by
 rw[hasseDeriv_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
 simp [Finset.sum_range_succ]

private theorem uvf (p:F[X]):derivative (p^2)=0:=by
 rw[pow_two,derivative_mul,mul_comm (derivative p) p,CharTwo.add_self_eq_zero]

private theorem uAEb (p:F[X]):hasseDeriv 2 (p^2)=(derivative p)^2:=by
 rw[pow_two,u3M,pow_two,mul_comm (hasseDeriv 2 p) p,add_right_comm,
   CharTwo.add_self_eq_zero,zero_add]

theorem u0E (a:F[X]):derivative (a^32)=0:=by
 rw[show (32:ℕ)=16*2 by decide,pow_mul,uvf]
private theorem uAcq (a:F[X]):hasseDeriv 2 (a^32)=0:=by
 rw[show (32:ℕ)=(8*2)*2 by decide,pow_mul,uAEb,pow_mul,uvf]
 simp

private theorem uAnL {x:F} {u:F[X]} (dv:(Polynomial.X-C x)^3∣u):
 u.eval x=0 ∧ (derivative u).eval x=0 ∧ (hasseDeriv 2 u).eval x=0:=by
 obtain ⟨p,rfl⟩:=dv
 rw[pow_succ,u3M,u3M,derivative_mul,derivative_mul,uvf]
 simp [eval_add,eval_mul]

theorem flat67 {a b c l:F[X]} {x:F} (dl:(derivative l).eval x≠0)
 (dv:(Polynomial.X-C x)^3∣a^32*l^2+b^32*l+c^32):
 a.eval x=0 ∧ b.eval x=0 ∧ c.eval x=0:=by
 obtain ⟨u,v,w⟩:=uAnL dv
 simp only[map_add,derivative_mul,u0E,uvf,zero_mul,mul_zero,zero_add,
   add_zero,eval_mul,eval_pow] at v
 have bz:b.eval x=0:=eq_zero_of_pow_eq_zero ((mul_eq_zero.mp v).resolve_right dl)
 simp only[map_add,u3M,u0E,uAcq,uAEb,zero_mul,mul_zero,
   zero_add,add_zero,eval_add,eval_mul,eval_pow,bz,zero_pow (by decide:(32:ℕ)≠0)] at w
 have az:a.eval x=0:=eq_zero_of_pow_eq_zero
   ((mul_eq_zero.mp w).resolve_right (pow_ne_zero _ dl))
 simp only[eval_add,eval_mul,eval_pow,bz,az,zero_pow (by decide:(32:ℕ)≠0),
    zero_mul,zero_add] at u
 exact ⟨az,bz,eq_zero_of_pow_eq_zero u⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG.A73
end UnitRoot67
section UnitThin67
section EarlierProof
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG.A73
open ucw Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F)

def rowY:List BF64:=[elt 3219054769039023589, elt 4905658328622405976, elt 9790303672268925674, elt 12512217216284816199, elt 15564115458513917550]
def rowH:List BF64:=[elt 1462363865569063631, elt 13441323501902239633, elt 2322049297448366215, elt 7356811269969866638, elt 495541006127658561, elt 7549703835726118081, elt 7048459002220392391, elt 17888673349677367955, elt 7210186885956321138, elt 6279147176467313812, elt 18061388202325500989, 1]
def rowT:List BF64:=[elt 13657924709529744658, elt 10691319207687222433, elt 12837109281354727646, elt 15046176037176858228]
def rowZ:List BF64:=[elt 2640793060517281414, elt 13245862441871548291, elt 15502004945857205487]
private theorem splitH:high3=plus rowY (ucw.shift 5 rowH):=by decide +kernel
private theorem splitL:ucw.sq low3=plus (plus rowT (ucw.scale (elt 9695297803910308202) low3)) (ucw.shift 5 [elt 955542819736927190]):=by decide +kernel
private theorem splitY:rowY=plus (plus (ucw.scale (elt 1915357188908879222) low3) (ucw.scale (elt 8615348176850615613) rowT)) rowZ:=by decide +kernel

theorem high67:linear η high3=linear η rowY+(linear η rowH)^32:=by
 unfold linear
 rw[splitH,lplus,lshift]
 rfl

theorem degH67:(linear η rowH).natDegree=2048:=
 udv η rowH 11 (by decide) (by decide +kernel)

def unt:Shape (linear η low3) (linear η rowY) where
 t:=linear η rowT
 z:=linear η rowZ
 β:=η (elt 9695297803910308202)
 γ:=η (elt 1915357188908879222)
 δ:=η (elt 8615348176850615613)
 q:=(linear η [elt 955542819736927190])^32
 dl:=udv η low3 4 (by decide) (by decide +kernel)
 dy:=udv η rowY 4 (by decide) (by decide +kernel)
 dt:=udv η rowT 3 (by decide) (by decide +kernel)
 dz:=udv η rowZ 2 (by decide) (by decide +kernel)
 dq:=⟨_,rfl⟩
 qd:=by rw[natDegree_pow];exact Nat.mul_le_mul_left 32 (ujC η _ 0 (by decide))
 low:=by
  unfold linear
  rw[←lsq,splitL,lplus,lplus,lscale,lshift]
  rfl
 high:=by
  unfold linear
  conv => lhs;rw[splitY,lplus,lplus,lscale,lscale]
  rfl

theorem u0G (xs:List BF64):derivative (linear η xs)=C (η (atIndex xs 0)):=by
 cases xs with
 | nil=>simp [linear,ucw.leval,atIndex]
 | cons a as=>
  rw[uAA7,derivative_add,derivative_C_mul,derivative_X,derivative_expand]
  rw[CharP.cast_eq_zero (R:=F[X]) 2];simp [atIndex]

theorem u1v:∃ a:F,a≠0 ∧ derivative (linear η low3)=C a:=
 ⟨_, (map_ne_zero η).mpr (show atIndex low3 0≠0 from by decide +kernel),u0G η _⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG.A73
end EarlierProof
end UnitThin67
end ProofsLevelU73
end
section
section UnitMinor67
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.ucG.A67
open Polynomial
noncomputable section
variable {F:Type} [Field F]

def det67 (a b c d f g:F[X]):F[X]:=(a*g-c*d)^2-(a*f-b*d)*(b*g-c*f)

theorem uBlO {a b c d f g:F[X]} {m:ℕ}
 (da:a.natDegree≤m) (db:b.natDegree≤m) (dc:c.natDegree≤m)
 (dd:d.natDegree≤m) (df:f.natDegree≤m) (dg:g.natDegree≤m):
 (det67 a b c d f g).natDegree≤4*m:=by
 have pair {w x y z:F[X]} (dw:w.natDegree≤m) (dx:x.natDegree≤m)
   (dy:y.natDegree≤m) (dz:z.natDegree≤m):(w*x-y*z).natDegree≤m+m:=
  (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dw dx))
     (natDegree_mul_le.trans (Nat.add_le_add dy dz)))
 apply (natDegree_sub_le _ _).trans
 refine max_le ?_ (natDegree_mul_le.trans (le_trans (Nat.add_le_add (pair da df db dd)
    (pair db dg dc df)) (by omega)))
 rw[natDegree_pow]
 have:=pair da dg dc dd
 omega

theorem uAvo {a b c p e:F[X]} (cp:IsCoprime e p)
 (hp:246≤p.natDegree) (db:b.natDegree≤22) (dc:c.natDegree≤22)
 (nz:a≠0∨b≠0∨c≠0):a*p^2+b*p*e+c*e^2≠0:=by
 intro eq
 have h (x:F[X]) (dx:x.natDegree≤22) (w:p∣x):x=0:=by
  by_contra nzx
  have:=natDegree_le_of_dvd w nzx
  omega
 have zc:c=0:=h _ dc ((show IsCoprime p (e^2) from cp.symm.pow_right).dvd_of_dvd_mul_right
   ⟨-(a*p+b*e),by linear_combination eq⟩)
 rw[zc,zero_mul,add_zero] at eq
 have pn:p≠0:=by intro z;rw[z,natDegree_zero] at hp;omega
 have small:a*p+b*e=0:=by
  apply mul_left_cancel₀ pn
  linear_combination eq
 have zb:b=0:=h _ db (cp.symm.dvd_of_dvd_mul_right ⟨-a,by linear_combination small⟩)
 rw[zb,zero_mul,add_zero] at small
 have za:=(mul_eq_zero.mp small).resolve_right pn
 exact nz.elim (· za) (fun u=>u.elim (· zb) (· zc))

theorem uBlQ {a b c d f g h p e:F[X]} (cp:IsCoprime e p) (en:e≠0)
 (hp:246≤p.natDegree) (dp:p.natDegree≤269) (de:e.natDegree≤269) (dh:h.natDegree=512)
 (da:a.natDegree≤22) (db:b.natDegree≤22) (dc:c.natDegree≤22)
 (dd:d.natDegree≤22) (df:f.natDegree≤22) (dg:g.natDegree≤22)
 (nz:a≠0∨b≠0∨c≠0)
 (eq:(a*p^2+b*p*e+c*e^2)*h+(d*p^2+f*p*e+g*e^2)=0):
 det67 a b c d f g≠0:=by
 let A:=a*p^2+b*p*e+c*e^2
 have live:A≠0:=uAvo cp hp db dc nz
 have hn:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 have gap {u v:F[X]} (dv:v.natDegree<512) (we:u*h+v=0):u=0:=by
  by_contra un
  have d:=natDegree_mul un hn
  rw[eq_neg_of_add_eq_zero_left we,natDegree_neg] at d
  omega
 by_cases az:a=0
 ·have lowB:(d*p^2+f*p*e+g*e^2).natDegree≤560:=by
   apply (natDegree_add_le _ _).trans
   refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
   ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
   ·apply natDegree_mul_le.trans;apply (Nat.add_le_add natDegree_mul_le le_rfl).trans;omega
   apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  have sz:=natDegree_mul live hn
  unfold A at sz
  rw[eq_neg_of_add_eq_zero_left eq,natDegree_neg] at sz
  have bz:b=0:=by
   by_contra bn
   have pn:p≠0:=by intro z;rw[z,natDegree_zero] at hp;omega
   rw[az,zero_mul,zero_add,show b*p*e+c*e^2=(b*p+c*e)*e by ring,
      natDegree_mul (left_ne_zero_of_mul (show (b*p+c*e)*e≠0 from by
       simpa only [A,az,zero_mul,zero_add,show b*p*e+c*e^2=(b*p+c*e)*e by ring] using live)) en] at sz
   have d1:=natDegree_mul bn pn
   have d2:(c*e).natDegree≤c.natDegree+e.natDegree:=natDegree_mul_le
   rw[natDegree_add_eq_left_of_natDegree_lt (by omega:(c*e).natDegree<(b*p).natDegree)] at sz
   omega
  have cn: c≠0:=(nz.resolve_left (not_not.mpr az)).resolve_left (not_not.mpr bz)
  have dn:d≠0:=by
   intro dz
   have short:(b*p+c*e)*h+(f*p+g*e)=0:=by
    apply mul_left_cancel₀ en
    rw[az,dz] at eq
    linear_combination eq
   have gv:(f*p+g*e).natDegree<512:=by
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    apply max_lt <;> apply lt_of_le_of_lt natDegree_mul_le <;> omega
   have zw:=gap gv short
   rw[bz,zero_mul,zero_add] at zw
   exact (mul_ne_zero cn en) zw
  simp [det67,az,bz,cn,dn]
 have large:512≤(a*h+d).natDegree:=by
  have dg':=natDegree_mul az hn
  rw[natDegree_add_eq_left_of_natDegree_lt (by omega:d.natDegree<(a*h).natDegree)]
  omega
 let P:=a*f-b*d
 let Q:=a*g-c*d
 have rel:e*(P*p+Q*e)= -(a*h+d)*A:=by
  unfold P Q A
  linear_combination a*eq
 intro zero
 have fac:P^2*A=(P*p+Q*e)*(a*P*p+(b*P-a*Q)*e):=by
  unfold P Q A
  unfold det67 at zero
  linear_combination a*e^2*zero
 have nzp:P≠0:=by
  intro z
  have q:Q^2=0:=by
   change Q^2-P*(b*g-c*f)=0 at zero
   simpa only [z,zero_mul,sub_zero] using zero
  have ne:a*h+d≠0:=by intro w;rw[w,natDegree_zero] at large;omega
  have nz:=mul_ne_zero (neg_ne_zero.mpr ne) live
  rw[←rel,z,eq_zero_of_pow_eq_zero q,zero_mul,zero_mul,zero_add,mul_zero] at nz
  exact nz rfl
 let u:=a*P*p+(b*P-a*Q)*e
 have link:P^2*e= -(a*h+d)*u:=by
  apply mul_right_cancel₀ live
  change P^2*e*A= -(a*h+d)*u*A
  linear_combination e*fac+u*rel
 have degp:P.natDegree≤44:=(natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans
    (by omega)) (natDegree_mul_le.trans (by omega)))
 have mn: -(a*h+d)*u≠0:=link ▸ mul_ne_zero (pow_ne_zero _ nzp) en
 have md:=natDegree_mul (left_ne_zero_of_mul mn) (right_ne_zero_of_mul mn)
 rw[←link,natDegree_mul (pow_ne_zero _ nzp) en,natDegree_pow,natDegree_neg] at md
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucG.A67
end UnitMinor67

section UnitRise67
set_option maxHeartbeats 1300000
set_option maxRecDepth 4800
open scoped Classical
namespace ProximityPrize.SubmissionBinaryLower.ucG.A67
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]
variable {l y:F[X]} (s:Shape l y)

private theorem keep67 {n r v:F[X]} (hv:uok s v)
 (hi:n.natDegree+8≤r.natDegree)
 (mod:r.natDegree%64=8 ∨ r.natDegree%64=40 ∨ r.natDegree%64=48):
 n.natDegree+8≤(r+v).natDegree:=by
 have hv0:=hv.rest
 have ne:r.natDegree≠v.natDegree:=by omega
 rw[dom67 ne]
 exact hi.trans (le_max_left _ _)

private theorem uDbH {n a b c v:F[X]} (hv:uok s v)
 (eq:n=a*s.t+b*l+c) (da:a≠0→a.natDegree+64≤n.natDegree)
 (db:b≠0→b.natDegree+64≤n.natDegree) (dc:c.natDegree=n.natDegree)
 (hc:Block c) (nc:c≠0):n.natDegree+8≤(y*n+v).natDegree:=by
 have al:(a*s.t).natDegree+32≤n.natDegree ∨ a*s.t=0:=by
  by_cases z:a=0
  ·right;simp [z]
  left;have:=(show (a*s.t).natDegree≤a.natDegree+s.t.natDegree from natDegree_mul_le)
  have:=s.dt
  specialize da z
  omega
 have bl:(b*l).natDegree+32≤n.natDegree ∨ b*l=0:=by
  by_cases z:b=0
  ·right;simp [z]
  left;have:=(show (b*l).natDegree≤b.natDegree+l.natDegree from natDegree_mul_le)
  have:=s.dl
  specialize db z
  omega
 have nl:(y*(a*s.t+b*l)).natDegree≤n.natDegree:=by
  by_cases z:a*s.t=0∧b*l=0
  ·simp [z.1,z.2]
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add le_rfl (natDegree_add_le _ _)).trans
  rw[s.dy]
  rcases al with aa|aa <;> rcases bl with bb|bb
  ·omega
  ·rw[bb,natDegree_zero];omega
  ·rw[aa,natDegree_zero];omega
  exact (z ⟨aa,bb⟩).elim
 have zn:s.z≠0:=by intro z;have d:=s.dz;rw[z,natDegree_zero] at d;omega
 let r:=s.z*c+y*(a*s.t+b*l)
 have dr:r.natDegree=n.natDegree+8:=by
  have d:(s.z*c).natDegree=n.natDegree+8:=by rw[natDegree_mul zn nc,s.dz,dc,add_comm]
  exact (natDegree_add_eq_left_of_natDegree_lt (by omega)).trans d
 let u:=C s.δ*c*s.t+C s.γ*c*l+0
 have cut:uok s u:=⟨_,_,_,hc.sc _,hc.sc _,⟨0,by simp⟩,rfl⟩
 rw[show y*n+v=r+(v+u) by unfold r u;rw[eq];simp only[s.high];ring]
 have cd:=hc.deg
 exact keep67 s (hv.plus cut) dr.ge (by omega)

private theorem uCXQ {n a b c v:F[X]} (hv:uok s v)
 (eq:n=a*s.t+b*l+c) (da:a.natDegree≤b.natDegree)
 (dc:c.natDegree≤b.natDegree) (db:n.natDegree=b.natDegree+32)
 (ha:Block a) (hb:Block b) (nb:b≠0):
 n.natDegree+8≤(y*n+v).natDegree:=by
 let m:=C s.δ*b+C s.γ*a
 let r:=m*l*s.t+s.z*b*l
 let q:=(C s.δ*s.t+s.z)*a*s.t+y*c
 have nz:s.z≠0:=by intro z;have d:=s.dz;rw[z,natDegree_zero] at d;omega
 have nt:s.t≠0:=by intro z;have d:=s.dt;rw[z,natDegree_zero] at d;omega
 have nl:l≠0:=by intro z;have d:=s.dl;rw[z,natDegree_zero] at d;omega
 have mb:Block m:=(hb.sc _).add (ha.sc _)
 have b0:=hb.deg
 have dr:n.natDegree+8≤r.natDegree ∧ (r.natDegree%64=40 ∨ r.natDegree%64=48):=by
  have dz:(s.z*b*l).natDegree=b.natDegree+40:=by
   rw[natDegree_mul (mul_ne_zero nz nb) nl,natDegree_mul nz nb,s.dz,s.dl];omega
  unfold r
  by_cases mz:m=0
  ·rw[mz,zero_mul,zero_mul,zero_add,dz];omega
  have md:(m*l*s.t).natDegree=m.natDegree+48:=by
   rw[natDegree_mul (mul_ne_zero mz nl) nt,natDegree_mul mz nl,s.dl,s.dt]
  have:=mb.deg
  rw[dom67 (p:=m*l*s.t) (q:=s.z*b*l) (by omega)]
  omega
 have dq:q.natDegree≤n.natDegree:=by
  have d:(C s.δ*s.t+s.z).natDegree≤16:=(natDegree_add_le _ _).trans
    (max_le ((natDegree_C_mul_le _ _).trans s.dt.le) (s.dz.trans_le (by decide)))
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  ·apply natDegree_mul_le.trans
   apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
   rw[s.dt];omega
  apply natDegree_mul_le.trans
  rw[s.dy];omega
 have eq':y*n+v=r+q+(v+C s.γ*b*l^2):=by unfold r m q;rw[eq];simp only[s.high];ring
 rw[eq']
 have dv:=hv.plus (uAp0 s (hb.sc s.γ))
 have hq:(r+q).natDegree=r.natDegree:=natDegree_add_eq_left_of_natDegree_lt (by omega)
 exact keep67 s dv (by rw[hq];exact dr.1) (by rw[hq];exact .inr dr.2)

theorem rise67 {n v:F[X]} (hn:uok s n) (hv:uok s v) (nn:n≠0):
 n.natDegree+8≤(y*n+v).natDegree:=by
 obtain ⟨a,b,c,ha,hb,hc,eq⟩:=hn
 obtain ⟨da,db,dc,dn⟩:=u4i s ha hb hc
 rw[←eq] at da db dc dn
 have a0:=ha.deg
 have b0:=hb.deg
 have c0:=hc.deg
 have lt (h:n.natDegree%64=0) :
   (a≠0→a.natDegree+64≤n.natDegree) ∧ (b≠0→b.natDegree+64≤n.natDegree):=by
  exact ⟨fun na=>by specialize da na;omega,fun nb=>by specialize db nb;omega⟩
 have top (h:n.natDegree≠0):n.natDegree≤max (max (if a=0 then 0 else a.natDegree+16)
   (if b=0 then 0 else b.natDegree+32)) c.natDegree:=by
  rw[eq]
  apply (natDegree_add_le _ _).trans
  apply max_le_max _ le_rfl
  apply (natDegree_add_le _ _).trans
  apply max_le_max
  ·split
   ·rename_i he; simp[he]
   rw[←s.dt];exact natDegree_mul_le
  split
  ·rename_i he; simp[he]
  rw[←s.dl];exact natDegree_mul_le
 rcases dn with dz|dz|dz
 ·obtain ⟨ca,cb⟩:=lt dz
  have both:c.natDegree=n.natDegree ∧ c≠0:=by
   by_cases sm:n.natDegree=0
   ·have az:a=0:=by by_contra nz;specialize ca nz;omega
    have bz:b=0:=by by_contra nz;specialize cb nz;omega
    simp only[az,bz,zero_mul,zero_add] at eq
    exact eq ▸ ⟨rfl,nn⟩
   have u:=top sm
   have outside:(if a=0 then 0 else a.natDegree+16)<n.natDegree:=by
    split
    ·omega
    ·specialize ca (by assumption);omega
   have inside:(if b=0 then 0 else b.natDegree+32)<n.natDegree:=by
    split
    ·omega
    ·specialize cb (by assumption);omega
   exact ⟨by omega,by intro z;rw[z,natDegree_zero] at dc u;omega⟩
  exact uDbH s hv eq ca cb both.1 hc both.2
 ·have yn:y≠0:=by intro z;have d:=s.dy;rw[z,natDegree_zero] at d;omega
  have d:n.natDegree+32=(y*n).natDegree:=by rw[natDegree_mul yn nn,s.dy,add_comm]
  exact keep67 s hv (by omega) (by omega)
 have t:=top (by omega)
 have aa:a.natDegree+16<n.natDegree:=by
  by_cases az:a=0
  ·rw[az,natDegree_zero];omega
  specialize da az;omega
 have nb:b≠0:=by
  intro z
  rw[if_pos z] at t
  split at t <;> omega
 have same:n.natDegree=b.natDegree+32:=by
  rw[if_neg nb] at t
  specialize db nb
  split at t <;> omega
 exact uCXQ s hv eq (by omega) (by omega) same ha hb nb
end
end ProximityPrize.SubmissionBinaryLower.ucG.A67
end UnitRise67

section UnitSqueeze67
section EarlierProof
set_option maxHeartbeats 1300000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ucG.A67
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]

def Prim67 (a b c d f g:F[X]):Prop:=∀x:F,
 a.eval x=0→b.eval x=0→c.eval x=0→d.eval x=0→f.eval x=0→g.eval x=0→False

private theorem uBT8 {a b c d f g l:F[X]} {x:F}
 (u:(a^64*l^2+b^64*l+c^64).eval x=0)
 (v:(d^64*l^2+f^64*l+g^64).eval x=0):
 (det67 a b c d f g).eval x=0:=by
 let t:=((frobeniusEquiv F 2).symm^[6]) (l.eval x)
 have dt:t^64=l.eval x:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 (l.eval x) 6
 have grab {A B C₀:F[X]} (h:(A^64*l^2+B^64*l+C₀^64).eval x=0):
    A.eval x*t^2+B.eval x*t+C₀.eval x=0:=by
  simp only [eval_add,eval_mul,eval_pow,←dt] at h
  apply eq_zero_of_pow_eq_zero (n:=2^6)
  rw[add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
  linear_combination h
 have ax:=grab u
 have dx:=grab v
 let P:=a.eval x*f.eval x-b.eval x*d.eval x
 have left:a.eval x*g.eval x-c.eval x*d.eval x= -P*t:=by
  unfold P
  linear_combination a.eval x*dx-d.eval x*ax
 have right:b.eval x*g.eval x-c.eval x*f.eval x=P*t^2:=by
  unfold P
  linear_combination b.eval x*dx-f.eval x*ax
 simp only[det67,eval_sub,eval_mul,eval_pow]
 rw[left,right]
 unfold P;ring

theorem uCNf [IsAlgClosed F] {a b c d f g l M:F[X]} {m:ℕ}
 (da:a.natDegree≤m) (db:b.natDegree≤m) (dc:c.natDegree≤m)
 (dd:d.natDegree≤m) (df:f.natDegree≤m) (dg:g.natDegree≤m)
 (dn:det67 a b c d f g≠0) (prim:Prim67 a b c d f g)
 (dl:∀x:F,(derivative l).eval x≠0)
 (mn:M≠0) (inN:M∣a^64*l^2+b^64*l+c^64) (inT:M∣d^64*l^2+f^64*l+g^64):
 (∀x:F,M.rootMultiplicity x≤2) ∧ M.natDegree≤8*m:=by
 classical
 have cap (x:F):M.rootMultiplicity x≤2:=by
  by_contra! bad
  have dv:(Polynomial.X-C x)^3∣M:=(le_rootMultiplicity_iff mn).mp (by omega)
  obtain ⟨za,zb,zc⟩:=flat67 (dl x) (dvd_trans dv inN)
  obtain ⟨zd,zf,zg⟩:=flat67 (dl x) (dvd_trans dv inT)
  exact prim x za zb zc zd zf zg
 refine ⟨cap,?_⟩
 have sub:M∣(det67 a b c d f g)^2:=by
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots mn
  apply Multiset.le_iff_count.mpr
  intro x
  rw[count_roots,count_roots,pow_two,rootMultiplicity_mul (mul_ne_zero dn dn)]
  by_cases z:M.eval x=0
  ·have vanish {u:F[X]} (d:M∣u):u.eval x=0:=by
    obtain ⟨r,rfl⟩:=d;rw[eval_mul,z,zero_mul]
   have v:=uBT8 (vanish inN) (vanish inT)
   have pd:=(rootMultiplicity_pos dn).mpr (show (det67 a b c d f g).IsRoot x from v)
   have:=cap x
   omega
  rw[rootMultiplicity_eq_zero z];simp
 have size:=natDegree_le_of_dvd sub (pow_ne_zero 2 dn)
 rw[natDegree_pow] at size
 have:=uBlO da db dc dd df dg
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucG.A67
end EarlierProof

set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.ucG.A67
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2] [PerfectRing F 2]

private theorem u5Z {p e a b c:F[X]} (hp:246≤p.natDegree) (en:e≠0)
 (gap:e.natDegree+8≤p.natDegree) (sz:(a*p^2+b*p*e+c*e^2).natDegree≤48)
 (db:b.natDegree≤6) (dc:c.natDegree≤6):a=0 ∧ b=0:=by
 have pn:p≠0:=by intro z;rw[z,natDegree_zero] at hp;omega
 have cg:(c*e^2).natDegree≤c.natDegree+2*e.natDegree:=by
  apply natDegree_mul_le.trans;rw[natDegree_pow]
 have az:a=0:=by
  by_contra an
  have atp:=natDegree_mul an (pow_ne_zero 2 pn)
  rw[natDegree_pow] at atp
  have bt:(b*p*e).natDegree≤b.natDegree+p.natDegree+e.natDegree:=
   natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)
  have lt:(b*p*e+c*e^2).natDegree<(a*p^2).natDegree:=
    lt_of_le_of_lt (natDegree_add_le _ _) (by omega)
  rw[add_assoc,natDegree_add_eq_left_of_natDegree_lt lt] at sz
  omega
 refine ⟨az,?_⟩
 by_contra bn
 have bt:=natDegree_mul (mul_ne_zero bn pn) en
 rw[natDegree_mul bn pn] at bt
 rw[az,zero_mul,zero_add,natDegree_add_eq_left_of_natDegree_lt (by omega)] at sz
 omega

theorem uDdp [IsAlgClosed F] {p e h l y a b c d f g:F[X]}
 (s:Shape l y) (dh:h.natDegree=512) (dl:∀x:F,(derivative l).eval x≠0)
 (cp:IsCoprime e p) (en:e≠0) (top:246≤max p.natDegree e.natDegree)
 (dp:p.natDegree≤269) (de:e.natDegree≤269)
 (da:a.natDegree≤22) (db:b.natDegree≤22) (dc:c.natDegree≤22)
 (dd:d.natDegree≤22) (df:f.natDegree≤22) (dg:g.natDegree≤22)
 (nz:a≠0∨b≠0∨c≠0) (prim:Prim67 a b c d f g)
 (low:(a*p^2+b*p*e+c*e^2)*h+(d*p^2+f*p*e+g*e^2)=0)
 (high:p*(a^64*l^2+b^64*l+c^64)=e*(y*(a^64*l^2+b^64*l+c^64)+(d^64*l^2+f^64*l+g^64))):
 a=0 ∧ b=0 ∧ 246≤p.natDegree ∧ d.natDegree≤6 ∧ f.natDegree≤6 ∧ g.natDegree≤6 ∧
 ∃M:F[X],M≠0 ∧ c^64=e*M ∧ ∀x:F,M.rootMultiplicity x≤2:=by
 let N:=a^64*l^2+b^64*l+c^64
 let T:=d^64*l^2+f^64*l+g^64
 obtain ⟨ns,an,bn,cn,eq⟩:=u5Y s a b c
 obtain ⟨ts,dn,fn,gn,_⟩:=u5Y s d f g
 have nn:N≠0:=by intro z;obtain ⟨r,u,v⟩:=eq z;exact nz.elim (· r) (fun h=>h.elim (· u) (· v))
 have grow:N.natDegree+8≤(y*N+T).natDegree:=rise67 s ns ts nn
 have wn:y*N+T≠0:=by intro z;rw[z,natDegree_zero] at grow;omega
 change p*N=e*(y*N+T) at high
 have pn:p≠0:=left_ne_zero_of_mul (show p*N≠0 from high.symm ▸ mul_ne_zero en wn)
 have hdp:=congrArg natDegree high
 rw[natDegree_mul pn nn,natDegree_mul en wn] at hdp
 have gap:e.natDegree+8≤p.natDegree:=by omega
 have hp:246≤p.natDegree:=by omega
 have live:=uBlQ cp en hp dp de dh da db dc dd df dg nz low
 have ed:e∣N:=cp.dvd_of_dvd_mul_left ⟨_,high⟩
 obtain ⟨M,mx⟩:=ed
 have mn:M≠0:=by intro z;apply nn;rw[mx,z,mul_zero]
 have mt:T=(p-y*e)*M:=by
  apply mul_left_cancel₀ en
  rw[mx] at high
  linear_combination -high
 let m:=max (max (max a.natDegree b.natDegree) c.natDegree)
    (max (max d.natDegree f.natDegree) g.natDegree)
 obtain ⟨cap,bound⟩:=uCNf (m:=m) (M:=M) (by unfold m;clear * -;omega)
    (by unfold m;clear * -;omega) (by unfold m;clear * -;omega) (by unfold m;clear * -;omega) (by unfold m;clear * -;omega)
    (by unfold m;clear * -;omega) live prim dl mn ⟨e,by rw[mul_comm M];exact mx⟩
    ⟨p-y*e,by rw[mul_comm M];exact mt⟩
 have nd:N.natDegree≤269+8*m:=by rw[mx];exact natDegree_mul_le.trans (Nat.add_le_add de bound)
 have td:T.natDegree≤301+8*m:=by
  rw[mt];apply natDegree_mul_le.trans
  apply Nat.add_le_add _ bound
  exact (natDegree_sub_le _ _).trans (max_le (by omega)
      (natDegree_mul_le.trans (by rw[s.dy];omega)))
 have m6:m≤6:=by
  change (a^64*l^2+b^64*l+c^64).natDegree≤269+8*m at nd
  change (d^64*l^2+f^64*l+g^64).natDegree≤301+8*m at td
  have r:64*m≤365+8*m:=by clear * - an bn cn dn fn gn nd td m;unfold m at *;omega
  omega
 have hn:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
 have sd:=natDegree_mul (uAvo cp hp db dc nz) hn
 rw[eq_neg_of_add_eq_zero_left low,natDegree_neg] at sd
 have boundB:(d*p^2+f*p*e+g*e^2).natDegree≤560:=by
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
  ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  ·apply natDegree_mul_le.trans;apply (Nat.add_le_add natDegree_mul_le le_rfl).trans;omega
  apply natDegree_mul_le.trans;rw[natDegree_pow];omega
 unfold m at m6
 obtain ⟨za,zb⟩:=u5Z (a:=a) (b:=b) (c:=c) hp en gap (by omega) (by omega) (by omega)
 refine ⟨za,zb,hp,by omega,by omega,by omega,M,mn,?_,cap⟩
 simpa only[N,za,zb,zero_pow (by decide:(64:ℕ)≠0),zero_mul,zero_add] using mx
end
end ProximityPrize.SubmissionBinaryLower.ucG.A67
end UnitSqueeze67
end
section
section
set_option maxHeartbeats 2700000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.ucG.uxY
open ucw uk4
open Polynomial hiding leval
open scoped Classical BigOperators
noncomputable section
variable {F R:Type} [Field F] [CommRing R] [Algebra F R]
theorem uDGo (x y:R) 
  (rx:Red F x y 64 5 (x^64)) (ry:Red F x y 121 5 (y^8))
  (gen:∀M:Submodule F R,(∀i:ℕ,x^i∈M)→⊤≤M)
  (sz:64*8=Module.finrank F R):LinearIndependent F (xy x y 64 8):=by
 let V:=Submodule.span F (Set.range (xy x y 64 8))
 have aux (n:ℕ) (i j:ℕ) (eq:2*i+31*j=n):x^i*y^j∈V:=by
  induction n using Nat.strong_induction_on generalizing i j with
  | ind n ih =>
   by_cases u:64≤ i
   ·obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le u
    have h:=rx (V.comap (LinearMap.mulRight F (x^i*y^j)))
    rw[pow_add,mul_assoc]
    apply h
    ·intro a ha
     change x^a*(x^i*y^j)∈V
     rw[←mul_assoc,←pow_add]
     apply ih _ _ _ _ rfl
     omega
    ·intro b hb
     change y^b*(x^i*y^j)∈V
     rw[mul_left_comm,←pow_add]
     apply ih _ _ _ _ rfl
     omega
   by_cases v:8≤j
   ·obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le v
    have h:=ry (V.comap (LinearMap.mulRight F (x^i*y^j)))
    rw[pow_add,mul_left_comm]
    apply h
    ·intro a ha
     change x^a*(x^i*y^j)∈V
     rw[←mul_assoc,←pow_add]
     apply ih _ _ _ _ rfl
     omega
    ·intro b hb
     change y^b*(x^i*y^j)∈V
     rw[mul_left_comm,←pow_add]
     apply ih _ _ _ _ rfl
     omega
   exact Submodule.subset_span ⟨(⟨i,by omega⟩,⟨j,by omega⟩),rfl⟩
 apply linearIndependent_of_top_le_span_of_card_eq_finrank
 ·apply gen
  intro i
  simpa using aux _ i 0 rfl
 ·simpa using sz

section
variable [CharP R 2] (η:BF64 →+* F)
private theorem short (M:Submodule F R) (y:R) (hy:∀i:ℕ,i<5→(i=3→False)→y^i∈M)
  (cs:List BF64) (i:ℕ) (h:i+cs.length≤3):
  leval ((algebraMap F R).comp η) cs (y^(2^i))∈M:=by
 induction cs generalizing i with
 | nil=>exact M.zero_mem
 | cons c cs ih=>
  rw[List.length_cons] at h
  rw[leval,←pow_mul,←pow_succ]
  refine M.add_mem ?_ (ih _ (by omega))
  have lt:2^i<5:=by
   have g:2^i≤(2:ℕ)^2:=Nat.pow_le_pow_right (by decide) (by omega)
   omega
  simpa only [Algebra.smul_def,RingHom.comp_apply] using M.smul_mem (η c) (hy _ lt (by have ii:i≤2:=by omega
                                                                                       interval_cases i <;> decide))
theorem narrow {hs:List BF64} (cert:Certificate 6 3 hs)
  (x:R) (α:F) (xp:x^(2^(6+3))=algebraMap F R α) :
  let y:=leval ((algebraMap F R).comp η) hs x
  (∀M:Submodule F R,(∀i:ℕ,i<64→x^i∈M)→(∀j:ℕ,j<5→(j=3→False)→y^j∈M)→ (x^(2^6))∈M)∧(∀M:Submodule F R,(∀i:ℕ,i<64→x^i∈M)→(∀j:ℕ,j<5→(j=3→False)→y^j∈M)→ (y^(2^3))∈M):=by
 intro y
 have step (M:Submodule F R) (hx:∀i:ℕ,i<2^6→x^i∈M) (hy:∀j:ℕ,j<5→(j=3→False)→y^j∈M)
   (q cs:List BF64) (cl:cs.length≤3) (cc:clean 6 (6+3) 0 (plus q (mix cs hs))) :
   leval ((algebraMap F R).comp η) q x∈M:=by
  have high (i:ℕ) (hi:6+3≤ i):x^(2^i)∈M:=by
   obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le hi
   rw[pow_add,pow_mul,xp,←map_pow]
   simpa only [Algebra.smul_def,pow_zero,mul_one] using
    M.smul_mem (α^(2^v)) (hx 0 (by positivity))
  have v:=small_val η M x hx high _ 0 cc
  have u:=short η M y hy cs 0 (by simpa using cl)
  simp only[pow_zero,pow_one,lplus,mix_val] at v u
  simpa only [y,add_sub_cancel_right] using M.sub_mem v u
 constructor
 ·intro M hx hy
  have w:=step M hx hy _ _ cert.cl cert.cu
  simpa [lshift,leval] using w
 ·intro M hx hy
  have w:=step M hx hy _ _ cert.dl cert.du
  simpa only [lshift,y] using w

end
variable [CharP F 2]
private theorem evalspan (q:F[X]) (M:Submodule F (AdjoinRoot q)) (t:F[X]) (k:ℕ)
 (hk:t.natDegree<k) (hx:∀i:ℕ,i<k→(AdjoinRoot.root q)^i∈M):
 AdjoinRoot.mk q t∈M:=by
 rw[as_sum_range_C_mul_X_pow t,map_sum]
 apply M.sum_mem
 intro i hi
 rw[map_mul,AdjoinRoot.mk_C,map_pow,AdjoinRoot.mk_X]
 have lt:=Finset.mem_range.mp hi
 simpa only[Algebra.smul_def,AdjoinRoot.algebraMap_eq] using M.smul_mem (t.coeff i) (hx i (by omega))
theorem uBUz [CharP F 2] (η:BF64 →+* F)  {hs:List BF64}
  (cert:Certificate 6 3 hs) (T:F[X]) (ht:T.natDegree≤15) (α:F):
  let q: F[X]:=(Polynomial.X-C α)^(2^(6+3))
  LinearIndependent F (xy (AdjoinRoot.root q) (AdjoinRoot.mk q (linear η hs+T)) (2^6) (2^3)):=by
 intro q
 have deg:q.natDegree=2^(6+3):=by unfold q;rw[natDegree_pow,natDegree_X_sub_C,mul_one]
 have hq:q.degree≠0:=fun z=>by
  have v:q.natDegree=0:=by rw[natDegree,z];rfl
  rw[deg] at v
  exact (by positivity:0<(2:ℕ)^(6+3)).ne' v
 haveI:CharP (AdjoinRoot q) 2:=charP_of_injective_ringHom (AdjoinRoot.coe_injective hq) 2
 have xp:(AdjoinRoot.root q)^(2^(6+3))=algebraMap F (AdjoinRoot q) (α^(2^(6+3))):=by
  have u:=AdjoinRoot.mk_self (f:=q)
  change AdjoinRoot.mk q ((Polynomial.X-C α)^(2^(6+3)))=0 at u
  rw[map_pow,map_sub,AdjoinRoot.mk_X,AdjoinRoot.mk_C,sub_pow_char_pow,sub_eq_zero] at u
  rw[map_pow];exact u
 have eq:AdjoinRoot.mk q (linear η hs)=leval ((algebraMap F (AdjoinRoot q)).comp η) hs (AdjoinRoot.root q):=by
  rw[←AdjoinRoot.aeval_eq,aeval_def,u0T]
 have s:=narrow η cert _ _ xp
 rw[←eq] at s
 let x:=AdjoinRoot.root q
 let y:=AdjoinRoot.mk q (linear η hs)
 let u:=AdjoinRoot.mk q T
 have pow (M:Submodule F (AdjoinRoot q)) (hx:∀i:ℕ,i<64→x^i∈M)
   (hy:∀i:ℕ,i<5→(y+u)^i∈M):
   ∀i:ℕ,i<5→ (i=3 → False) → y^i∈M:=by
  have ps (r:ℕ) (hr:2^r≤4):y^(2^r)∈M:=by
   have a:=hy (2^r) (by omega)
   rw[add_pow_char_pow _ _ 2] at a
   have b:u^(2^r)∈M:=by
    unfold u;rw[←map_pow]
    apply evalspan q M _ 64 _ hx
    rw[natDegree_pow]
    exact lt_of_le_of_lt (Nat.mul_le_mul hr ht) (by decide)
   simpa using M.sub_mem a b
  intro i hi ne
  have ni:i≠3:=ne
  have d:i=0 ∨ i=1 ∨ i=2 ∨ i=4:=by omega
  rcases d with rfl|rfl|rfl|rfl
  ·simpa using hy 0 (by decide)
  ·exact ps 0 (by decide)
  ·exact ps 1 (by decide)
  ·exact ps 2 (by decide)
 rw[map_add]
 apply uDGo
 ·intro M hx hy
  apply s.1 M hx
  exact pow M hx hy
 ·intro M hx hy
  change (y+u)^(2^3)∈M
  rw[add_pow_char_pow _ _ 2]
  have xx:∀i:ℕ,i<64→x^i∈M:=fun i hi=>hx i (by omega)
  refine M.add_mem (s.2 M xx (pow M xx hy)) ?_
  unfold u;rw[←map_pow]
  apply evalspan q M _ 121 _ hx
  rw[natDegree_pow]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ ht) (by decide)
 ·intro M gen u _
  obtain ⟨p,rfl⟩:=AdjoinRoot.mk_surjective u
  rw[as_sum_range_C_mul_X_pow p,map_sum]
  apply M.sum_mem
  intro i _
  rw[map_mul,AdjoinRoot.mk_C,map_pow,AdjoinRoot.mk_X]
  simpa only [Algebra.smul_def,AdjoinRoot.algebraMap_eq] using M.smul_mem (p.coeff i) (gen i)
 ·have qn:q≠0:=by intro z;rw[z,natDegree_zero] at deg;exact (by positivity:0<(2:ℕ)^(6+3)).ne deg
  rw[(AdjoinRoot.powerBasis qn).finrank,AdjoinRoot.powerBasis_dim,deg,pow_add];decide
theorem uCOF [CharP F 2] (η:BF64 →+* F)  {a b:ℕ} (ha:a=6) (hb:b=3) {hs:List BF64}
  (cert:Certificate 6 3 hs) (T:F[X]) (ht:T.natDegree≤15) {e:F[X]} (ep:0<e.natDegree)
  (c:Fin (2^a) × Fin (2^b) → F)
  (dv:e^(2^(a+b)) ∣ ∑ i,C (c i)*xy Polynomial.X (linear η hs+T) (2^a) (2^b) i) :
  ∀i,c i=0:=by
 let L:=AlgebraicClosure F
 let σ:=algebraMap F L
 have dp:(e.map σ).degree≠0:=by
  intro z
  have h:(e.map σ).natDegree=0:=by rw[natDegree,z];rfl
  rw[natDegree_map] at h
  omega
 obtain ⟨α,ar⟩:=IsAlgClosed.exists_root (e.map σ) dp
 let q: L[X]:=(Polynomial.X-C α)^(2^(a+b))
 let φ: F[X]→+*L[X]:=mapRingHom σ
 let ψ: L[X]→+*AdjoinRoot q:=AdjoinRoot.mk q
 have d':q∣φ (∑ i,C (c i)*xy Polynomial.X (linear η hs+T) (2^a) (2^b) i):=by
  refine dvd_trans ?_ (map_dvd φ dv)
  rw[map_pow]
  exact pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr ar) _
 have z:=AdjoinRoot.mk_eq_zero.mpr d'
 have hh:φ (linear η hs)=linear (σ.comp η) hs:=by
  unfold linear
  rw[leval_map]
  have cm:φ.comp (C.comp η)=C.comp (σ.comp η):=by
   ext t
   simp[φ]
  rw[cm]
  simp[φ]
 have eq:∑ i,σ (c i) • xy (AdjoinRoot.root q) (ψ (linear (σ.comp η) hs+T.map σ)) (2^a) (2^b) i=0:=by
  rw[map_sum,map_sum] at z
  refine Eq.trans (Finset.sum_congr rfl ?_) z
  intro i _
  unfold xy
  simp only[Algebra.smul_def,map_mul,map_pow,map_add,hh]
  simp[φ,ψ,AdjoinRoot.algebraMap_eq]
 subst a b
 intro i
 exact σ.injective ((Fintype.linearIndependent_iff.mp (uBUz (σ.comp η) cert (T.map σ) (by rw[natDegree_map];exact ht) α)
  (fun i=>σ (c i)) eq i).trans (map_zero σ).symm)
variable {S:Source F} {D:ℕ} {l p:F[X]}
theorem offsetCut (η:BF64 →+* F) {a b:ℕ} {hs:List BF64}
  (ha:a=6) (hb:b=3) (cert:Certificate 6 3 hs) (T:F[X]) (ht:T.natDegree≤15)
  (f:Frame S (2^(a+b)) D (linear η hs) l p)
  (hd:(linear η hs+T).natDegree=D) (ep:0<S.e.natDegree) (m k c n r M:ℕ)
  (em:2^b=m+1) (ek:2^a=k+1) (e0:Packed S 1 0 c 1) (e1:Packed S 1 0 c (linear η hs+T))
  (pos:0<r) (low:r≤2^(a+b)) (high:k+m*D+n*S.U.natDegree<(M+1)*r)
  (count:(m*c+k+1)*r<(n+1)*((k+1)*(m+1))):Cut S M:=by
 let h:=linear η hs+T
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e^S.ℓ).natDegree≤S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let I:=Fin (2^a) × Fin (2^b)
 let v:=S.e^S.ℓ
 let R (z:Fin (n+1) × I):=xy Polynomial.X h (2^a) (2^b) z.2*S.U^z.1.val*v^(n-z.1.val)
 have pk (z:Fin (n+1) × I):Packed S m (n*S.ℓ) (m*c+k) (R z):=by
  have d1:z.2.1.val≤k:=by have:=z.2.1.isLt;omega
  have d2:z.2.2.val≤m:=by have:=z.2.2.isLt;omega
  have p1:Packed S m 0 (m*c) (h^z.2.2.val):=by
   have u:=(e0.pow (m-z.2.2.val)).mul (e1.pow z.2.2.val)
   rw[one_pow,one_mul,mul_one,mul_one,mul_zero,mul_zero,zero_add,
    ←add_mul,Nat.sub_add_cancel d2] at u
   exact u
  have p2:Packed S m 0 (m*c+k) (xy Polynomial.X h (2^a) (2^b) z.2):=by
   rw[xy,mul_comm (Polynomial.X^z.2.1.val)]
   exact (p1.shift z.2.1.val).raise (Nat.add_le_add_left d1 _)
  have u:=(p2.mul (pu.pow z.1.val)).mul (pv.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[←add_mul,Nat.add_sub_of_le (show z.1.val≤n by omega)] at u
  exact u
 have top (z:Fin (n+1) × I):(R z).natDegree≤k+m*D+n*S.U.natDegree:=by
  have d1:z.2.1.val≤k:=by have:=z.2.1.isLt;omega
  have d2:z.2.2.val≤m:=by have:=z.2.2.isLt;omega
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc]
  refine Nat.add_le_add ?_ ?_
  ·apply natDegree_mul_le.trans
   rw[natDegree_X_pow,natDegree_pow,show h.natDegree=D from hd]
   exact Nat.add_le_add d1 (Nat.mul_le_mul_right D d2)
  ·rw[natDegree_pow,natDegree_pow]
   apply le_trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ dv))
   rw[←add_mul,Nat.add_sub_of_le (show z.1.val≤n by omega)]
 have inj (w:Fin (n+1) × I→F) (ne:w≠0) :(∑ z,C (w z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (w (j,i))*xy Polynomial.X h (2^a) (2^b) i
  have red (j:Fin (n+1)) (e:v∣W j):∀i,w (j,i)=0:=by
   unfold v at e
   rw[f.len] at e
   exact uCOF η ha hb cert T ht ep (fun i=>w (j,i)) e
  have pass (j) (d:v∣W j):W j=0:=by
   unfold W
   simp only[red j d,map_zero,zero_mul,Finset.sum_const_zero]
  intro zero
  have u:(∑j:Fin (n+1),W j*S.U^j.val*v^(n-j.val))=0:=by
   rw[←zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  have z:=layers (pow_ne_zero S.ℓ f.en) f.redU.symm n W pass u
  apply ne
  funext ⟨j,i⟩
  exact red j (by rw[z];exact dvd_zero _) i
 have nc:(m*c+k+1)*r<Fintype.card (Fin (n+1) × I):=by
  simpa only [I,Fintype.card_prod,Fintype.card_fin,ek,em] using count
 obtain ⟨g,gn,dg,w⟩:=interpolateWith S R m (n*S.ℓ) (m*c+k) r _ pk top inj (by rwa [f.len]) nc
 exact ⟨r,pos,g,gn,dg.trans_lt high,w⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG.uxY
end
section
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.ucG.uxY
open ucw Polynomial
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]} (η:BF64 →+* F)
local notation "Hi" => linear η high7
local notation "Lo" => linear η low7

private theorem clearLead {e v:F[X]} (en:e≠0) (b:ℕ) (le:v.natDegree≤e.natDegree+b+1):
 ∃z:F,(v+C z*(Polynomial.X^(b+1)*e)).natDegree≤e.natDegree+b:=by
 let q:=Polynomial.X^(b+1)*e
 have dq:q.natDegree=e.natDegree+b+1:=by
  unfold q;rw[natDegree_mul (pow_ne_zero _ X_ne_zero) en,natDegree_X_pow];omega
 let z:= -v.coeff (e.natDegree+b+1)/q.leadingCoeff
 refine ⟨z,?_⟩
 change (v+C z*q).natDegree≤_
 have ub:(v+C z*q).natDegree≤e.natDegree+b+1:=
  (natDegree_add_le _ _).trans (max_le le ((natDegree_C_mul_le _ _).trans dq.le))
 by_contra! h
 have eq:(v+C z*q).natDegree=e.natDegree+b+1:=by omega
 have n:v+C z*q≠0:=by intro hn;rw[hn,natDegree_zero] at eq;omega
 have nz:(v+C z*q).coeff (v+C z*q).natDegree≠0:=leadingCoeff_ne_zero.mpr n
 apply nz
 have qn:q≠0:=by intro z;rw[z,natDegree_zero] at dq;omega
 rw[eq,coeff_add,coeff_C_mul,show q.coeff (e.natDegree+b+1)=q.leadingCoeff by rw[←dq];rfl,
  div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr qn),add_neg_cancel]

private def form (a b c:F):F[X]:=C a*Polynomial.X^4+C b*Polynomial.X^2+C c*Polynomial.X
private theorem fdeg (a b c:F):(form a b c).natDegree≤4:=by
 unfold form
 refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
 all_goals apply (natDegree_C_mul_le _ _).trans;simp
private theorem feval (a b c:F) (R:Type) [CommRing R] [CharP R 2] (σ:F→+*R) (x y:R):
 (form a b c).eval₂ σ (x+y)=(form a b c).eval₂ σ x+(form a b c).eval₂ σ y:=by
 simp only [form,eval₂_add,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]
 rw[show (4:ℕ)=2^2 by decide,add_pow_char_pow _ _ 2,add_pow_char _ _ 2]
 ring
private theorem fee (a b c:F) (k:ℕ) (hk:k=0∨k=4∨k=8):
 ∃ Q:F[X][X],Q.natDegree≤k ∧
  ∀ (R:Type) [CommRing R] [CharP R 2] (σ:F→+*R) (x y:R),
    (Polynomial.X^k*form a b c).eval₂ σ (x+y)=(Polynomial.X^k*form a b c).eval₂ σ x+see σ x y Q:=by
 rcases hk with rfl|hk
 ·refine ⟨C (form a b c),by rw[natDegree_C],?_⟩
  intro R _ _ σ x y
  rw[pow_zero,one_mul,see_eval,feval]
 let L:=form a b c
 refine ⟨Polynomial.X^k*C L + C (Polynomial.X^k)*here L + C (Polynomial.X^k*L),?_,?_⟩
 ·refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
  ·exact natDegree_mul_le.trans (by rw[natDegree_X_pow,natDegree_C,add_zero])
  ·apply (natDegree_C_mul_le _ _).trans
   exact (here_deg L).trans ((fdeg _ _ _).trans (by omega))
  ·rw[natDegree_C];omega
 intro R _ _ σ x y
 obtain ⟨i,hi⟩:∃i:ℕ,k=2^i:=by rcases hk with rfl|rfl;exact ⟨2,rfl⟩;exact ⟨3,rfl⟩
 unfold L
 simp only [map_pow,map_add,map_mul,see_X,see_eval,see_here,eval₂_mul,eval₂_pow,eval₂_X]
 rw[hi,add_pow_char_pow _ _ 2,feval]
 ring
theorem split (f:Frame S 512 4096 Hi Lo p)
 (k:ℕ) (hk:k=0∨k=4∨k=8) (dp:p.natDegree=S.e.natDegree+k+4) :
 (∃z:F,(p+C z*(Polynomial.X^(k+4)*S.e)).natDegree=S.e.natDegree+k+3) ∨
 (∃T:F[X],T.natDegree≤15 ∧ Packed S 1 0 (S.e.natDegree+k) (Hi+T)):=by
 obtain ⟨a,ha⟩:=clearLead (v:=p) f.en (k+3) (by omega)
 by_cases h:(p+C a*(Polynomial.X^(k+4)*S.e)).natDegree=S.e.natDegree+k+3
 ·exact .inl ⟨a,h⟩
 right
 have ha':(p+C a*(Polynomial.X^(k+4)*S.e)).natDegree≤S.e.natDegree+k+2:=by
  change (p+C a*(Polynomial.X^(k+4)*S.e)).natDegree≤S.e.natDegree+(k+3) at ha
  omega
 obtain ⟨b,hb⟩:=clearLead (v:=p+C a*(Polynomial.X^(k+4)*S.e)) f.en (k+1) (by omega)
 obtain ⟨c,hc⟩:=clearLead (v:=p+C a*(Polynomial.X^(k+4)*S.e)+C b*(Polynomial.X^(k+2)*S.e)) f.en k (by omega)
 let T:=Polynomial.X^k*form a b c
 have dc:(p+T*S.e).natDegree≤S.e.natDegree+k:=by
  rw[show p+T*S.e=p+C a*(Polynomial.X^(k+4)*S.e)+C b*(Polynomial.X^(k+2)*S.e)+C c*(Polynomial.X^(k+1)*S.e) by unfold T form;rw[pow_add,pow_add,pow_add];ring]
  exact hc
 obtain ⟨Q,dq,hq⟩:=fee a b c k hk
 let h:=Hi
 refine ⟨T,?_,here S.e*(C h+Q)+here (p+T*S.e),?_,?_⟩
 ·apply natDegree_mul_le.trans
  rw[natDegree_X_pow]
  have:=fdeg a b c
  omega
 ·refine (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add (here_deg _) ?_)) ((here_deg _).trans dc))
  exact (natDegree_add_le _ _).trans (max_le (by rw[natDegree_C];omega) dq)
 intro R _ _ σ x y nil hJ hU he
 rw[f.ej,eval₂_add,eval₂_mul] at hJ
 simp only [pow_one,pow_zero,one_mul,map_add,map_mul,see_here,see_eval,eval₂_add,eval₂_mul]
 change S.e.eval₂ σ x*((Hi).eval₂ σ (x+y)+T.eval₂ σ (x+y))=_
 have qt:T.eval₂ σ (x+y)=T.eval₂ σ x+see σ x y Q:=hq R σ x y
 rw[f.high R σ x y,qt]
 unfold h
 linear_combination hJ - (p.eval₂ σ x)*CharTwo.two_eq_zero (R:=R)
end
end ProximityPrize.SubmissionBinaryLower.ucG.uxY
end
section
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.ucG.uxY
open ucw Polynomial
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]} (η:BF64 →+* F)
local notation "Hi" => linear η high7
local notation "Lo" => linear η low7
local notation "xx" => (Polynomial.X:F[X])
private theorem highD : (Hi).natDegree=4096:=
 udv η high7 12 (by decide) (by decide +kernel)

private theorem gap : (Hi-xx^4096).natDegree≤2048:=by
 have le:(Hi-xx^4096).natDegree≤4096:=
  (natDegree_sub_le _ _).trans (max_le (highD η).le (by rw[natDegree_X_pow]))
 by_contra! h
 have hn:Hi-xx^4096≠0:=by intro a;rw[a,natDegree_zero] at h;omega
 have nz:(Hi-xx^4096).coeff (Hi-xx^4096).natDegree≠0:=leadingCoeff_ne_zero.mpr hn
 generalize (Hi-xx^4096).natDegree=n at nz le h
 by_cases eq:n=4096
 ·subst n
  apply nz
  rw[coeff_sub,coeff_X_pow_self,show (4096:ℕ)=2^12 by decide,uek,
   show atIndex high7 12=1 by decide +kernel,map_one,sub_self]
 rw[coeff_sub,coeff_X_pow,if_neg (by omega),sub_zero] at nz
 obtain ⟨j,rfl⟩:=usv η high7 n nz
 by_cases a:j≤11
 ·have b:2^j≤2048:=Nat.pow_le_pow_right (by decide:0<2) a
  omega
 have b:4096≤2^j:=Nat.pow_le_pow_right (by decide:0<2) (show 12≤j by omega)
 omega

private theorem residual (n:ℕ):
 ((Hi)^(n+1)-xx^(4096*(n+1))).natDegree≤4096*n+2048:=by
 induction n with
 | zero=>simpa using gap η
 | succ n ih=>
  let u:=Hi
  rw[show (Hi)^(n+1+1)-xx^(4096*(n+1+1))=
        ((Hi)^(n+1)-xx^(4096*(n+1)))*Hi+xx^(4096*(n+1))*(Hi-xx^4096) by
          rw[pow_succ (Hi) (n+1),Nat.mul_succ 4096 (n+1),pow_add]; ring]
  apply (natDegree_add_le _ _).trans
  refine max_le (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_)
  ·rw[highD η];omega
  ·rw[natDegree_X_pow]
   have:=gap η
   omega
private theorem edgeD (f:Frame S 512 4096 Hi Lo p) (n:ℕ) (a:F)
 (e:(p+C a*(xx^(4*(n+1))*S.e)).natDegree=S.e.natDegree+4*n+3):
 (S.U^2+C (-(a^1024))*((S.e^512)^2*(Hi)^(n+1))).natDegree=
    1024*S.e.natDegree+(4096*n+3072):=by
 let b:=p+C a*(xx^(4*(n+1))*S.e)
 let r:=(Hi)^(n+1)-xx^(4096*(n+1))
 let w:=(Lo)^2-C (a^1024)*r
 have hlow:(Lo).natDegree≤256:=ujC η low7 8 (by decide)
 have hw:w.natDegree≤4096*n+2048:=by
  apply (natDegree_sub_le _ _).trans
  refine max_le (by rw[natDegree_pow];omega) ((natDegree_C_mul_le _ _).trans (residual η n))
 have eq:S.U^2+C (-(a^1024))*((S.e^512)^2*(Hi)^(n+1))=b^1024+(S.e^512)^2*w:=by
  unfold b w r
  rw[f.eu,f.len,add_pow_char _ _ 2,show (1024:ℕ)=2^10 by decide,
     add_pow_char_pow _ _ 2,mul_pow,mul_pow,mul_pow,←map_pow,←pow_mul,←pow_mul]
  rw[←pow_mul xx,show 4*(n+1)*2^10=4096*(n+1) by omega]
  rw[map_neg]
  rw[show (512:ℕ)*2=2^10 by decide]
  ring_nf;rw[CharTwo.two_eq_zero (R:=F[X]),mul_zero,add_zero]
 rw[eq,natDegree_add_eq_left_of_natDegree_lt]
 ·unfold b;rw[natDegree_pow,e];omega
 ·apply lt_of_le_of_lt natDegree_mul_le
  unfold b
  rw[natDegree_pow,natDegree_pow,natDegree_pow,e]
  omega
private theorem highPack {c:ℕ} (f:Frame S 512 4096 Hi Lo p)
 (cc:max S.e.natDegree p.natDegree≤c):
 Packed S 1 0 c 1 ∧ Packed S 1 0 c Hi:=by
 let h:=Hi
 have e0:Packed S 1 0 c (1:F[X]):=by
  refine ⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans cc),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c h:=by
  refine ⟨here S.e*C h-here p,?_,?_⟩
  ·apply (natDegree_sub_le _ _).trans
   apply le_trans _ cc
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C h).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_
  unfold h;rw[f.high R σ x y]
  linear_combination hJ
 exact ⟨e0,e1⟩
private theorem axisHi {c:ℕ} (f:Frame S 512 4096 Hi Lo p)
 (cc:max S.e.natDegree p.natDegree≤c):Axis S 1 0 c 0 4096:=by
 obtain ⟨a,b⟩:=highPack η f cc
 have d:=highD η
 exact ⟨⟨1,one_ne_zero,natDegree_one,a⟩,⟨Hi,by intro e;rw[e,natDegree_zero] at d;omega,d,b⟩⟩
theorem edgeAxis (f:Frame S 512 4096 Hi Lo p) (n:ℕ) (a:F)
 (e:(p+C a*(xx^(4*(n+1))*S.e)).natDegree=S.e.natDegree+4*n+3)
 (c:ℕ) (cc:max S.e.natDegree p.natDegree≤c):
 Axis S (n+1) (2*512) ((n+1)*c) (1024*S.e.natDegree) (4096*n+3072):=by
 obtain ⟨l,h⟩:=highPack η f cc
 obtain ⟨_,_,u,w⟩:=f.pack le_rfl
 rw[f.len] at u w
 have hi:=h.pow (n+1)
 have lo:=l.pow (n+1)
 simp only[mul_zero,one_pow,mul_one] at hi lo
 have ep:=(w.pow 2).mul lo
 have up:=(u.pow 2).mul lo
 have hp:=(w.pow 2).mul hi
 simp only[mul_zero,mul_one,zero_add,add_zero] at ep up hp
 have top:=up.add (hp.scale (-(a^1024)))
 have deg:=edgeD η f n a e
 refine ⟨⟨_,pow_ne_zero _ (pow_ne_zero _ f.en),?_,ep⟩,⟨_,?_,deg,top⟩⟩
 ·rw[natDegree_pow,natDegree_pow];omega
 ·intro he
  rw[he,natDegree_zero] at deg
  omega
end
end ProximityPrize.SubmissionBinaryLower.ucG.uxY
end
end
end
section
set_option maxHeartbeats 5600000
set_option maxRecDepth 6100
namespace ProximityPrize.SubmissionBinaryLower.ucG
open ucw
open Polynomial
open scoped Classical BigOperators
noncomputable section
namespace utN
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {D:ℕ} {p:F[X]}
variable {P:ℕ} {h l:F[X]}
private theorem uCGQ (f:Frame S P D h l p) (e0:S.e.natDegree=0) (miss:p.coeff 3=0) :
  ∃ q:F[X],q.natDegree≤ p.natDegree ∧
   (h+q).natDegree=S.J.natDegree∧(l+q^P).natDegree=S.U.natDegree ∧
   Universal S 1 (h+q)∧Universal S 1 (l+q^P)∧q.coeff 3=0:=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e0
 have zn:z≠0:=by intro hc;apply f.en;rw[←hz,hc,map_zero]
 let q:=C z⁻¹*p
 have id:C z*q=p:=by
  unfold q
  rw[←mul_assoc,←map_mul,mul_inv_cancel₀ zn,map_one,one_mul]
 have aa:C z*(h+q)=S.J:=by rw[mul_add,id,hz,mul_comm,f.ej]
 have bb:C (z^P)*(l+q^P)=S.U:=by
  rw[map_pow,mul_add,←mul_pow,id,hz,mul_comm,f.eu,f.len]
 have zero {t:F} {a b:F[X]} (tn:t≠0) (eq:C t*a=b)
   (univ:Universal S 1 b):Universal S 1 a:=by
  intro R _ _ σ x y nil hJ hU he
  have z:=univ R σ x y nil hJ hU he
  rw[←eq,map_mul] at z
  apply ((isUnit_iff_ne_zero.mpr tn).map ((eval₂RingHom σ (x+y)).comp C)).mul_right_inj.mp
  rw[mul_zero]
  exact z
 refine ⟨q,natDegree_C_mul_le _ _,by rw[←aa,natDegree_C_mul zn],
  by rw[←bb,natDegree_C_mul (pow_ne_zero _ zn)],zero zn aa ?_,zero (pow_ne_zero _ zn) bb ?_,by simp[q,coeff_C_mul,miss]⟩
 ·intro R _ _ σ x y nil hJ hU he
  rw[pow_one] at nil
  rw[nil,add_zero]
  exact hJ
 ·intro R _ _ σ x y nil hJ hU he
  rw[pow_one] at nil
  rw[nil,add_zero]
  exact hU
private theorem four_rank (η:BF64 →+* F) (lo hi:List BF64)
  (a b k m s j:ℕ) (f:Frame S (2^j) D (linear η hi) (linear η lo) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree≤4) (miss:p.coeff 3=0)
  (small:2^b*p.natDegree<2^s)
  (top1:2^a*S.U.natDegree≤2^(k+m)) (top2:2^b*S.J.natDegree≤2^(k+m))
  (dim:m<(a+1)+(b+1))
  (w:Fin (a+1) ⊕ Fin (b+1) → List BF64)
  (len:∀ i,s+(w i).length≤j)
  (inv:∀ i t,dot s (w i) (labels a b lo hi t)=if i=t then 1 else 0) :
  Cut S (2^k):=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e0
 have zn:z≠0:=by intro hc;apply f.en;rw[←hz,hc,map_zero]
 obtain ⟨q,dq,dv,du,zv,zu,qeq⟩:=uCGQ f e0 miss
 have sq:Sparse q:=by
  intro n pos nc
  have tn: n≤4:=(le_natDegree_of_ne_zero nc).trans (dq.trans dp)
  interval_cases n
  ·exact ⟨0,rfl⟩
  ·exact ⟨1,rfl⟩
  ·exact False.elim (nc qeq)
  ·exact ⟨2,rfl⟩
 let u:=linear η lo+q^(2^j)
 let v:=linear η hi+q
 apply sparse_cut S (orbit a b u v) k m
 ·rintro (i|i)
  ·exact ((ueW η lo).add (sq.twist j)).twist _
  ·exact ((ueW η hi).add sq).twist _
 ·rintro (i|i)
  ·change (u^(2^i.val)).natDegree≤_
   rw[natDegree_pow,show u.natDegree=S.U.natDegree from du]
   exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val≤ a by omega))).trans top1
  ·change (v^(2^i.val)).natDegree≤_
   rw[natDegree_pow,show v.natDegree=S.J.natDegree from dv]
   exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val≤ b by omega))).trans top2
 ·rintro (i|i) R _ _ σ x y nil hJ hU he
  ·rw[orbit,map_pow,show eval₂RingHom σ (x+y) u=0 from zu R σ x y nil hJ hU he,
    zero_pow (by positivity)]
  ·rw[orbit,map_pow,show eval₂RingHom σ (x+y) v=0 from zv R σ x y nil hJ hU he,
    zero_pow (by positivity)]
 ·apply recover η s w _ _ inv
  rintro i (t|t) n low high
  ·have nj:n< j:=high.trans_le (len i)
   rw[orbit,labels,←ujc]
   unfold u
   rw[add_pow_char_pow _ _ 2,coeff_add,add_eq_left]
   by_contra ne
   rw[←pow_mul,Nat.mul_comm,pow_mul] at ne
   obtain ⟨r,hr,_⟩:=uiL _ _ _ ne
   have rp:r≠0:=by intro rz;rw[rz,zero_mul] at hr;exact (by positivity:0<(2:ℕ)^n).ne' hr
   have ll:=Nat.le_mul_of_pos_left (2^j) (Nat.pos_of_ne_zero rp)
   have:=Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) nj
   omega
  ·rw[orbit,labels,←ujc]
   unfold v
   rw[add_pow_char_pow _ _ 2,coeff_add,add_eq_left]
   apply coeff_eq_zero_of_natDegree_lt
   rw[natDegree_pow]
   exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show t.val≤ b by omega)) dq) (small.trans_le (Nat.pow_le_pow_right (by decide) low))
 ·simpa only [Fintype.card_sum,Fintype.card_fin] using dim
section
local notation "Ix" => Fin 4 ⊕ Fin 2
private def u6l:Ix→List BF64:=
 Sum.elim ![[elt 4484140512773743042,elt 11019003446314711748,elt 11474893901739417222,elt 4592802528464326532,elt 575297296041717465,elt 11606435768587179088],[elt 5069854550960801788,elt 11056395828453456971,elt 6978550393047929951,elt 15083485153424511890,elt 5596783225622312916,elt 17130020895964281855],[elt 17013172287378878214,elt 8726590913316251093,elt 8899563601372593233,elt 4422803707134437194,elt 4919705436184828084,elt 12660926662767464806],[elt 7960768121735471064,elt 9174373127164473427,elt 11698955081846743912,elt 16830891607133168172,elt 8098643594530148623,elt 5822805944840499147]]
  ![[elt 11370794385020507288,elt 5848357017437396254,elt 7120604203648230154,elt 10699246508499918709,elt 15703462115485534240,elt 16083429801790702976],[elt 5823865400678720030,elt 17309659548417394329,elt 14508690096152417533,elt 15773013628286015220,elt 15890901953865735832,elt 11808140000249725071]]
private def uBfq:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369,elt 2627256842609167987,elt 16505615542411941983]
private theorem uAAE:labels 3 1 low7 high7 (Sum.inl 0)=uBfq:=by decide +kernel
private def uBfr:List BF64:=[0,elt 9158326827523393227,elt 6482736654892209697,elt 15876300802673912100,elt 13381561737605908189,elt 16992344487832168176,elt 9497451841950448962,elt 13830569347276752923,elt 2927571725181025902,elt 6465835359994121592]
private theorem uAAF:labels 3 1 low7 high7 (Sum.inl 1)=uBfr:=by decide +kernel
private def uBfs:List BF64:=[0,0,elt 13853645106257191410,elt 17908870440224204909,elt 2969542794763813517,elt 11875116620339056907,elt 789391445589156737,elt 15286385353061923909,elt 13060815038639359912,elt 7752938063327597967,elt 16851890254278694235]
private theorem uAAG:labels 3 1 low7 high7 (Sum.inl 2)=uBfs:=by decide +kernel
private def uBft:List BF64:=[0,0,0,elt 8090118790907838002,elt 4959244458758202839,elt 8853641157121574737,elt 12242529151800618435,elt 1728827783438920413,elt 4512669367666593824,elt 13240499667915595434,elt 14980625566574664329,elt 6907510793186970840]
private theorem uAAH:labels 3 1 low7 high7 (Sum.inl 3)=uBft:=by decide +kernel
private def uBfu:List BF64:=[elt 7749400760350612682,elt 1996493105157908309,elt 17414174628332667191,elt 3175425424908977877,elt 15607252919758498888,elt 1556635814323292854,elt 14975067897373785197,elt 14708047315811519506,elt 42203700401925416,elt 11358436996113392820,elt 17277542053276244951,elt 1584895018686421264,elt 1]
private theorem uAAI:labels 3 1 low7 high7 (Sum.inr 0)=uBfu:=by decide +kernel
private def uBfv:List BF64:=[0,elt 10350846048616532803,elt 6408802207450598605,elt 1394355242559128147,elt 3108625154537852106,elt 4073375863315135197,elt 6610380169721169096,elt 7445710693482303179,elt 7143937695300394226,elt 4990726079222186732,elt 11060270376076309754,elt 1950452029663107071,elt 840203972272512263,elt 1]
private theorem uAAJ:labels 3 1 low7 high7 (Sum.inr 1)=uBfv:=by decide +kernel
private theorem uDIZ:∀ t:Ix,dot 3 (u6l (Sum.inl 0)) (labels 3 1 low7 high7 t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uAAE];decide +kernel
 ·erw[uAAF];decide +kernel
 ·erw[uAAG];decide +kernel
 ·erw[uAAH];decide +kernel
 ·erw[uAAI];decide +kernel
 ·erw[uAAJ];decide +kernel
private theorem uDIa:∀ t:Ix,dot 3 (u6l (Sum.inl 1)) (labels 3 1 low7 high7 t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uAAE];decide +kernel
 ·erw[uAAF];decide +kernel
 ·erw[uAAG];decide +kernel
 ·erw[uAAH];decide +kernel
 ·erw[uAAI];decide +kernel
 ·erw[uAAJ];decide +kernel
private theorem uDIb:∀ t:Ix,dot 3 (u6l (Sum.inl 2)) (labels 3 1 low7 high7 t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uAAE];decide +kernel
 ·erw[uAAF];decide +kernel
 ·erw[uAAG];decide +kernel
 ·erw[uAAH];decide +kernel
 ·erw[uAAI];decide +kernel
 ·erw[uAAJ];decide +kernel
private theorem uDIc:∀ t:Ix,dot 3 (u6l (Sum.inl 3)) (labels 3 1 low7 high7 t)=
  if (Sum.inl 3)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uAAE];decide +kernel
 ·erw[uAAF];decide +kernel
 ·erw[uAAG];decide +kernel
 ·erw[uAAH];decide +kernel
 ·erw[uAAI];decide +kernel
 ·erw[uAAJ];decide +kernel
private theorem uDId:∀ t:Ix,dot 3 (u6l (Sum.inr 0)) (labels 3 1 low7 high7 t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uAAE];decide +kernel
 ·erw[uAAF];decide +kernel
 ·erw[uAAG];decide +kernel
 ·erw[uAAH];decide +kernel
 ·erw[uAAI];decide +kernel
 ·erw[uAAJ];decide +kernel
private theorem uDIe:∀ t:Ix,dot 3 (u6l (Sum.inr 1)) (labels 3 1 low7 high7 t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uAAE];decide +kernel
 ·erw[uAAF];decide +kernel
 ·erw[uAAG];decide +kernel
 ·erw[uAAH];decide +kernel
 ·erw[uAAI];decide +kernel
 ·erw[uAAJ];decide +kernel
theorem rank72 (η:BF64 →+* F)
  (f:Frame S 512 4096 (linear η high7) (linear η low7) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree≤2):Cut S 256:=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 have d:=f.jd
 apply u1d η low7 high7 3 1 8 5 3 9 f e0 (by omega)
  (by omega) (by omega) (by omega) (by decide) u6l
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact uDIZ
 ·exact uDIa
 ·exact uDIb
 ·exact uDIc
 ·exact uDId
 ·exact uDIe
end
section
local notation "Ix" => Fin 3 ⊕ Fin 3
private def uvg:Ix→List BF64:=
 Sum.elim ![[elt 5849802263833343786,elt 10241051082440116603,elt 9899571926773678717,elt 13290598168398527740,elt 12580852015109899118,elt 12070598949330898570],[elt 10090373176841441181,elt 12629510820501886547,elt 1617146457627576470,elt 2486309902922901480,elt 11273724950238368241,elt 11383021428616747799],[elt 10717902161105147872,elt 16450148077573577333,elt 2035396617818921125,elt 302741795305337271,elt 666531194222047216,elt 4975700188900284683]]
  ![[elt 13749650252719763435,elt 3082056269119695510,elt 15340129586819007308,elt 8091957543789279813,elt 8514302848195630614,elt 12081599063993206861],[elt 10307542972758182643,elt 15496651978797845121,elt 9141247024110447899,elt 10805731811449683198,elt 15228234944993218053,elt 1830767709786688498],[elt 17060135437099250691,elt 8546171806301071673,elt 12994416035417290752,elt 5349720407943126107,elt 12864929311080528048,elt 4504380010288028271]]
private def uAa1:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369,elt 2627256842609167987,elt 16505615542411941983,elt 2605943247650469149]
private theorem uxy:labels 2 2 low8 high8 (Sum.inl 0)=uAa1:=by decide +kernel
private def uAa2:List BF64:=[0,elt 9158326827523393227,elt 6482736654892209697,elt 15876300802673912100,elt 13381561737605908189,elt 16992344487832168176,elt 9497451841950448962,elt 13830569347276752923,elt 2927571725181025902,elt 6465835359994121592,elt 3017810787958839846]
private theorem uxz:labels 2 2 low8 high8 (Sum.inl 1)=uAa2:=by decide +kernel
private def uAa3:List BF64:=[0,0,elt 13853645106257191410,elt 17908870440224204909,elt 2969542794763813517,elt 11875116620339056907,elt 789391445589156737,elt 15286385353061923909,elt 13060815038639359912,elt 7752938063327597967,elt 16851890254278694235,elt 7964994287021530980]
private theorem ux1:labels 2 2 low8 high8 (Sum.inl 2)=uAa3:=by decide +kernel
private def uAa4:List BF64:=[elt 1462363865569063631,elt 13441323501902239633,elt 2322049297448366215,elt 7356811269969866638,elt 495541006127658561,elt 7549703835726118081,elt 7048459002220392391,elt 17888673349677367955,elt 7210186885956321138,elt 6279147176467313812,elt 18061388202325500989,elt 1]
private theorem ux2:labels 2 2 low8 high8 (Sum.inr 0)=uAa4:=by decide +kernel
private def uBf8:List BF64:=[0,elt 1996493105157908309,elt 17414174628332667191,elt 3175425424908977877,elt 15607252919758498888,elt 1556635814323292854,elt 14975067897373785197,elt 14708047315811519506,elt 42203700401925416,elt 11358436996113392820,elt 17277542053276244951,elt 1584895018686421264,elt 1]
private theorem uAAK:labels 2 2 low8 high8 (Sum.inr 1)=uBf8:=by decide +kernel
private def uBf9:List BF64:=[0,0,elt 6408802207450598605,elt 1394355242559128147,elt 3108625154537852106,elt 4073375863315135197,elt 6610380169721169096,elt 7445710693482303179,elt 7143937695300394226,elt 4990726079222186732,elt 11060270376076309754,elt 1950452029663107071,elt 840203972272512263,elt 1]
private theorem uAAL:labels 2 2 low8 high8 (Sum.inr 2)=uBf9:=by decide +kernel
private theorem uDIk:∀ t:Ix,dot 4 (uvg (Sum.inl 0)) (labels 2 2 low8 high8 t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uxy];decide +kernel
 ·erw[uxz];decide +kernel
 ·erw[ux1];decide +kernel
 ·erw[ux2];decide +kernel
 ·erw[uAAK];decide +kernel
 ·erw[uAAL];decide +kernel
private theorem uDIl:∀ t:Ix,dot 4 (uvg (Sum.inl 1)) (labels 2 2 low8 high8 t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uxy];decide +kernel
 ·erw[uxz];decide +kernel
 ·erw[ux1];decide +kernel
 ·erw[ux2];decide +kernel
 ·erw[uAAK];decide +kernel
 ·erw[uAAL];decide +kernel
private theorem uDIm:∀ t:Ix,dot 4 (uvg (Sum.inl 2)) (labels 2 2 low8 high8 t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uxy];decide +kernel
 ·erw[uxz];decide +kernel
 ·erw[ux1];decide +kernel
 ·erw[ux2];decide +kernel
 ·erw[uAAK];decide +kernel
 ·erw[uAAL];decide +kernel
private theorem uDIn:∀ t:Ix,dot 4 (uvg (Sum.inr 0)) (labels 2 2 low8 high8 t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uxy];decide +kernel
 ·erw[uxz];decide +kernel
 ·erw[ux1];decide +kernel
 ·erw[ux2];decide +kernel
 ·erw[uAAK];decide +kernel
 ·erw[uAAL];decide +kernel
private theorem uDIo:∀ t:Ix,dot 4 (uvg (Sum.inr 1)) (labels 2 2 low8 high8 t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uxy];decide +kernel
 ·erw[uxz];decide +kernel
 ·erw[ux1];decide +kernel
 ·erw[ux2];decide +kernel
 ·erw[uAAK];decide +kernel
 ·erw[uAAL];decide +kernel
private theorem uDIp:∀ t:Ix,dot 4 (uvg (Sum.inr 2)) (labels 2 2 low8 high8 t)=
  if (Sum.inr 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uxy];decide +kernel
 ·erw[uxz];decide +kernel
 ·erw[ux1];decide +kernel
 ·erw[ux2];decide +kernel
 ·erw[uAAK];decide +kernel
 ·erw[uAAL];decide +kernel
theorem rank82 (η:BF64 →+* F)
  (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree≤2):Cut S 256:=by
 have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*p.natDegree):=f.top
 have d:=f.jd
 apply u1d η low8 high8 2 2 8 5 4 10 f e0 (by omega)
  (by omega) (by omega) (by omega) (by decide) uvg
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact uDIk
 ·exact uDIl
 ·exact uDIm
 ·exact uDIn
 ·exact uDIo
 ·exact uDIp
end
section
local notation "Ix" => Fin 3 ⊕ Fin 4
private def utZ:Ix→List BF64:=
 Sum.elim ![[elt 3690567799491595744,elt 12579913165045486911,elt 7659881544491538515,elt 7969475100760793374,elt 11800212921961491651,elt 11408122756081771715,elt 2989469061241671850],[elt 11525591848393748723,elt 9519549576886704336,elt 4934133433850885392,elt 7716485378500346681,elt 6236162608959359747,elt 948174294202473944,elt 2013551018854598472],[elt 7760765532189594205,elt 11698525576379271572,elt 18058070288710113541,elt 6407640418712142404,elt 7664732091493413869,elt 8834234133943600231,elt 8595688034444051063]]
  ![[elt 3515089648967395780,elt 12918426265863888898,elt 316766108523097807,elt 5209281810017530047,elt 13416783356263886300,elt 5331309237202094332,elt 15281596770130371558],[elt 109303430355282122,elt 4472436182542379515,elt 13999361575485114702,elt 5922661422048535965,elt 11526672193649805324,elt 18056866548035667843,elt 13446185235958954578],[elt 1775659534597002222,elt 10277851827941605538,elt 2895955832529601838,elt 7157005712837390206,elt 6604101962169377402,elt 15126266576201752778,elt 11014273092827074077],[elt 13215949412165549161,elt 6066771125271579863,elt 11467034041485594157,elt 10304040030074613595,elt 9432373572555118097,elt 13599203587847518430,elt 11122387377283727815]]
private def uAa5:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369,elt 2627256842609167987,elt 16505615542411941983,elt 2605943247650469149,elt 6281003321732852859]
private theorem uvY:labels 2 3 low9 high9 (Sum.inl 0)=uAa5:=by decide +kernel
private def uAa6:List BF64:=[0,elt 9158326827523393227,elt 6482736654892209697,elt 15876300802673912100,elt 13381561737605908189,elt 16992344487832168176,elt 9497451841950448962,elt 13830569347276752923,elt 2927571725181025902,elt 6465835359994121592,elt 3017810787958839846,elt 12666161745327777090]
private theorem uvZ:labels 2 3 low9 high9 (Sum.inl 1)=uAa6:=by decide +kernel
private def uAa7:List BF64:=[0,0,elt 13853645106257191410,elt 17908870440224204909,elt 2969542794763813517,elt 11875116620339056907,elt 789391445589156737,elt 15286385353061923909,elt 13060815038639359912,elt 7752938063327597967,elt 16851890254278694235,elt 7964994287021530980,elt 18104793562557845593]
private theorem uva:labels 2 3 low9 high9 (Sum.inl 2)=uAa7:=by decide +kernel
private def uAa8:List BF64:=[elt 12238678262416052052,elt 4434217453538490520,elt 14863800344385871798,elt 831718630394178969,elt 15588305590881227224,elt 14402229958428825785,elt 6916148002011163310,elt 13931752214822562026,elt 868989363384747198,elt 6105703808822424813,elt 1]
private theorem uvb:labels 2 3 low9 high9 (Sum.inr 0)=uAa8:=by decide +kernel
private def uAa9:List BF64:=[0,elt 13441323501902239633,elt 2322049297448366215,elt 7356811269969866638,elt 495541006127658561,elt 7549703835726118081,elt 7048459002220392391,elt 17888673349677367955,elt 7210186885956321138,elt 6279147176467313812,elt 18061388202325500989,elt 1]
private theorem uvc:labels 2 3 low9 high9 (Sum.inr 1)=uAa9:=by decide +kernel
private def uBgF:List BF64:=[0,0,elt 17414174628332667191,elt 3175425424908977877,elt 15607252919758498888,elt 1556635814323292854,elt 14975067897373785197,elt 14708047315811519506,elt 42203700401925416,elt 11358436996113392820,elt 17277542053276244951,elt 1584895018686421264,elt 1]
private theorem u6d:labels 2 3 low9 high9 (Sum.inr 2)=uBgF:=by decide +kernel
private def uBgG:List BF64:=[0,0,0,elt 1394355242559128147,elt 3108625154537852106,elt 4073375863315135197,elt 6610380169721169096,elt 7445710693482303179,elt 7143937695300394226,elt 4990726079222186732,elt 11060270376076309754,elt 1950452029663107071,elt 840203972272512263,elt 1]
private theorem u6e:labels 2 3 low9 high9 (Sum.inr 3)=uBgG:=by decide +kernel
private theorem uDIv:∀ t:Ix,dot 4 (utZ (Sum.inl 0)) (labels 2 3 low9 high9 t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uvY];decide +kernel
 ·erw[uvZ];decide +kernel
 ·erw[uva];decide +kernel
 ·erw[uvb];decide +kernel
 ·erw[uvc];decide +kernel
 ·erw[u6d];decide +kernel
 ·erw[u6e];decide +kernel
private theorem uDIw:∀ t:Ix,dot 4 (utZ (Sum.inl 1)) (labels 2 3 low9 high9 t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uvY];decide +kernel
 ·erw[uvZ];decide +kernel
 ·erw[uva];decide +kernel
 ·erw[uvb];decide +kernel
 ·erw[uvc];decide +kernel
 ·erw[u6d];decide +kernel
 ·erw[u6e];decide +kernel
private theorem uDIx:∀ t:Ix,dot 4 (utZ (Sum.inl 2)) (labels 2 3 low9 high9 t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uvY];decide +kernel
 ·erw[uvZ];decide +kernel
 ·erw[uva];decide +kernel
 ·erw[uvb];decide +kernel
 ·erw[uvc];decide +kernel
 ·erw[u6d];decide +kernel
 ·erw[u6e];decide +kernel
private theorem uDIy:∀ t:Ix,dot 4 (utZ (Sum.inr 0)) (labels 2 3 low9 high9 t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uvY];decide +kernel
 ·erw[uvZ];decide +kernel
 ·erw[uva];decide +kernel
 ·erw[uvb];decide +kernel
 ·erw[uvc];decide +kernel
 ·erw[u6d];decide +kernel
 ·erw[u6e];decide +kernel
private theorem uDIz:∀ t:Ix,dot 4 (utZ (Sum.inr 1)) (labels 2 3 low9 high9 t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uvY];decide +kernel
 ·erw[uvZ];decide +kernel
 ·erw[uva];decide +kernel
 ·erw[uvb];decide +kernel
 ·erw[uvc];decide +kernel
 ·erw[u6d];decide +kernel
 ·erw[u6e];decide +kernel
private theorem uDI0:∀ t:Ix,dot 4 (utZ (Sum.inr 2)) (labels 2 3 low9 high9 t)=
  if (Sum.inr 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uvY];decide +kernel
 ·erw[uvZ];decide +kernel
 ·erw[uva];decide +kernel
 ·erw[uvb];decide +kernel
 ·erw[uvc];decide +kernel
 ·erw[u6d];decide +kernel
 ·erw[u6e];decide +kernel
private theorem uDI1:∀ t:Ix,dot 4 (utZ (Sum.inr 3)) (labels 2 3 low9 high9 t)=
  if (Sum.inr 3)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uvY];decide +kernel
 ·erw[uvZ];decide +kernel
 ·erw[uva];decide +kernel
 ·erw[uvb];decide +kernel
 ·erw[uvc];decide +kernel
 ·erw[u6d];decide +kernel
 ·erw[u6e];decide +kernel
theorem rank91 (η:BF64 →+* F)
  (f:Frame S 2048 1024 (linear η high9) (linear η low9) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree≤1):Cut S 128:=by
 have t:S.U.natDegree=max (2048*S.e.natDegree+1024) (2048*p.natDegree):=f.top
 have d:=f.jd
 apply u1d η low9 high9 2 3 7 6 4 11 f e0 (by omega)
  (by omega) (by omega) (by omega) (by decide) utZ
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact uDIv
 ·exact uDIw
 ·exact uDIx
 ·exact uDIy
 ·exact uDIz
 ·exact uDI0
 ·exact uDI1
end
section
local notation "Ix" => Fin 3 ⊕ Fin 2
private def uAAZ:Ix→List BF64:=
 Sum.elim ![[elt 15590375440546575243,elt 11061079570339879819,elt 17575463203400170066,elt 17989347811752876483,elt 1240116146800813610],[elt 18302411843839123562,elt 13457851698627948697,elt 2528664626344610688,elt 14627511806769980494,elt 11443505476673280392],[elt 603471950393575008,elt 2626520322407540352,elt 8819308331572773124,elt 5407446235289193967,elt 18127624859897612330]]
  ![[elt 15724689927439780153,elt 14240732063397884009,elt 10710617965278899231,elt 2596131722014713853,elt 14406353799947806833],[elt 12336734879877133490,elt 9414584303319772373,elt 13235702954534963763,elt 10622096393688228795,elt 8286282506027453661]]
private def uBfw:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369,elt 2627256842609167987,elt 16505615542411941983]
private theorem uAEI:labels 2 1 low7 high7 (Sum.inl 0)=uBfw:=by decide +kernel
private def uBfx:List BF64:=[0,elt 9158326827523393227,elt 6482736654892209697,elt 15876300802673912100,elt 13381561737605908189,elt 16992344487832168176,elt 9497451841950448962,elt 13830569347276752923,elt 2927571725181025902,elt 6465835359994121592]
private theorem uAEJ:labels 2 1 low7 high7 (Sum.inl 1)=uBfx:=by decide +kernel
private def uBfy:List BF64:=[0,0,elt 13853645106257191410,elt 17908870440224204909,elt 2969542794763813517,elt 11875116620339056907,elt 789391445589156737,elt 15286385353061923909,elt 13060815038639359912,elt 7752938063327597967,elt 16851890254278694235]
private theorem uAEK:labels 2 1 low7 high7 (Sum.inl 2)=uBfy:=by decide +kernel
private def uBfz:List BF64:=[elt 7749400760350612682,elt 1996493105157908309,elt 17414174628332667191,elt 3175425424908977877,elt 15607252919758498888,elt 1556635814323292854,elt 14975067897373785197,elt 14708047315811519506,elt 42203700401925416,elt 11358436996113392820,elt 17277542053276244951,elt 1584895018686421264,elt 1]
private theorem uAEL:labels 2 1 low7 high7 (Sum.inr 0)=uBfz:=by decide +kernel
private def uBf0:List BF64:=[0,elt 10350846048616532803,elt 6408802207450598605,elt 1394355242559128147,elt 3108625154537852106,elt 4073375863315135197,elt 6610380169721169096,elt 7445710693482303179,elt 7143937695300394226,elt 4990726079222186732,elt 11060270376076309754,elt 1950452029663107071,elt 840203972272512263,elt 1]
private theorem uAEM:labels 2 1 low7 high7 (Sum.inr 1)=uBf0:=by decide +kernel
private theorem uDIf:∀ t:Ix,dot 4 (uAAZ (Sum.inl 0)) (labels 2 1 low7 high7 t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uAEI];decide +kernel
 ·erw[uAEJ];decide +kernel
 ·erw[uAEK];decide +kernel
 ·erw[uAEL];decide +kernel
 ·erw[uAEM];decide +kernel
private theorem uDIg:∀ t:Ix,dot 4 (uAAZ (Sum.inl 1)) (labels 2 1 low7 high7 t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uAEI];decide +kernel
 ·erw[uAEJ];decide +kernel
 ·erw[uAEK];decide +kernel
 ·erw[uAEL];decide +kernel
 ·erw[uAEM];decide +kernel
private theorem uDIh:∀ t:Ix,dot 4 (uAAZ (Sum.inl 2)) (labels 2 1 low7 high7 t)=
  if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uAEI];decide +kernel
 ·erw[uAEJ];decide +kernel
 ·erw[uAEK];decide +kernel
 ·erw[uAEL];decide +kernel
 ·erw[uAEM];decide +kernel
private theorem uDIi:∀ t:Ix,dot 4 (uAAZ (Sum.inr 0)) (labels 2 1 low7 high7 t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uAEI];decide +kernel
 ·erw[uAEJ];decide +kernel
 ·erw[uAEK];decide +kernel
 ·erw[uAEL];decide +kernel
 ·erw[uAEM];decide +kernel
private theorem uDIj:∀ t:Ix,dot 4 (uAAZ (Sum.inr 1)) (labels 2 1 low7 high7 t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uAEI];decide +kernel
 ·erw[uAEJ];decide +kernel
 ·erw[uAEK];decide +kernel
 ·erw[uAEL];decide +kernel
 ·erw[uAEM];decide +kernel
theorem rank74 (η:BF64 →+* F)
  (f:Frame S 512 4096 (linear η high7) (linear η low7) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree≤4) (miss:p.coeff 3=0):Cut S 512:=by
 have t:S.U.natDegree=max (512*S.e.natDegree+256) (512*p.natDegree):=f.top
 have d:=f.jd
 apply four_rank η low7 high7 2 1 9 4 4 9 f e0 (by omega) miss
  (by omega) (by omega) (by omega) (by decide) uAAZ
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact uDIf
 ·exact uDIg
 ·exact uDIh
 ·exact uDIi
 ·exact uDIj
end
section
local notation "Ix" => Fin 2 ⊕ Fin 3
private def uAAa:Ix→List BF64:=
 Sum.elim ![[elt 6741475072710400891, elt 6379702957646824369, elt 3863032472426293048, elt 10562131234785902000, elt 2181887752068265593], [elt 15497744725710168672, elt 3055202196532373323, elt 12404434938294271633, elt 5532522105772100486, elt 6467759711728816480]]
  ![[elt 8759400471763468242, elt 8585996117361368089, elt 13502110880563641726, elt 15229772067307480630, elt 8131901448386285535], [elt 2350579836698423605, elt 18314770616819693041, elt 10135464428979990224, elt 5934986745384209439, elt 15741094969616798179], [elt 12654912737578656086, elt 2912180985770040540, elt 12180004776551316793, elt 10953331125746963262, elt 16976893271125668237]]
private def uBgA:List BF64:=[elt 15106501456131604877, elt 16495366075478174036, elt 6968005807143142718, elt 6599959795977431681, elt 6318006798845402184, elt 9920348466408400594, elt 12386826283731707369, elt 2627256842609167987, elt 16505615542411941983, elt 2605943247650469149]
private theorem uAEN:labels 1 2 low8 high8 (Sum.inl 0)=uBgA:=by decide +kernel
private def uBgB:List BF64:=[0, elt 9158326827523393227, elt 6482736654892209697, elt 15876300802673912100, elt 13381561737605908189, elt 16992344487832168176, elt 9497451841950448962, elt 13830569347276752923, elt 2927571725181025902, elt 6465835359994121592, elt 3017810787958839846]
private theorem uAEO:labels 1 2 low8 high8 (Sum.inl 1)=uBgB:=by decide +kernel
private def uBgC:List BF64:=[elt 1462363865569063631, elt 13441323501902239633, elt 2322049297448366215, elt 7356811269969866638, elt 495541006127658561, elt 7549703835726118081, elt 7048459002220392391, elt 17888673349677367955, elt 7210186885956321138, elt 6279147176467313812, elt 18061388202325500989, 1]
private theorem uAEP:labels 1 2 low8 high8 (Sum.inr 0)=uBgC:=by decide +kernel
private def uBgD:List BF64:=[0, elt 1996493105157908309, elt 17414174628332667191, elt 3175425424908977877, elt 15607252919758498888, elt 1556635814323292854, elt 14975067897373785197, elt 14708047315811519506, elt 42203700401925416, elt 11358436996113392820, elt 17277542053276244951, elt 1584895018686421264, 1]
private theorem uAEQ:labels 1 2 low8 high8 (Sum.inr 1)=uBgD:=by decide +kernel
private def uBgE:List BF64:=[0, 0, elt 6408802207450598605, elt 1394355242559128147, elt 3108625154537852106, elt 4073375863315135197, elt 6610380169721169096, elt 7445710693482303179, elt 7143937695300394226, elt 4990726079222186732, elt 11060270376076309754, elt 1950452029663107071, elt 840203972272512263, 1]
private theorem uAER:labels 1 2 low8 high8 (Sum.inr 2)=uBgE:=by decide +kernel
private theorem uDIq:∀ t:Ix,dot 5 (uAAa (Sum.inl 0)) (labels 1 2 low8 high8 t)=
  if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uAEN];decide +kernel
 ·erw[uAEO];decide +kernel
 ·erw[uAEP];decide +kernel
 ·erw[uAEQ];decide +kernel
 ·erw[uAER];decide +kernel
private theorem uDIr:∀ t:Ix,dot 5 (uAAa (Sum.inl 1)) (labels 1 2 low8 high8 t)=
  if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uAEN];decide +kernel
 ·erw[uAEO];decide +kernel
 ·erw[uAEP];decide +kernel
 ·erw[uAEQ];decide +kernel
 ·erw[uAER];decide +kernel
private theorem uDIs:∀ t:Ix,dot 5 (uAAa (Sum.inr 0)) (labels 1 2 low8 high8 t)=
  if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uAEN];decide +kernel
 ·erw[uAEO];decide +kernel
 ·erw[uAEP];decide +kernel
 ·erw[uAEQ];decide +kernel
 ·erw[uAER];decide +kernel
private theorem uDIt:∀ t:Ix,dot 5 (uAAa (Sum.inr 1)) (labels 1 2 low8 high8 t)=
  if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uAEN];decide +kernel
 ·erw[uAEO];decide +kernel
 ·erw[uAEP];decide +kernel
 ·erw[uAEQ];decide +kernel
 ·erw[uAER];decide +kernel
private theorem uDIu:∀ t:Ix,dot 5 (uAAa (Sum.inr 2)) (labels 1 2 low8 high8 t)=
  if (Sum.inr 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uAEN];decide +kernel
 ·erw[uAEO];decide +kernel
 ·erw[uAEP];decide +kernel
 ·erw[uAEQ];decide +kernel
 ·erw[uAER];decide +kernel
theorem rank84 (η:BF64 →+* F)
  (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree≤4) (miss:p.coeff 3=0):Cut S 512:=by
 have t:S.U.natDegree=max (1024*S.e.natDegree+512) (1024*p.natDegree):=f.top
 have d:=f.jd
 apply four_rank η low8 high8 1 2 9 4 5 10 f e0 (by omega) miss
  (by omega) (by omega) (by omega) (by decide) uAAa
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact uDIq
 ·exact uDIr
 ·exact uDIs
 ·exact uDIt
 ·exact uDIu
end
end utN
end
end ProximityPrize.SubmissionBinaryLower.ucG
end
