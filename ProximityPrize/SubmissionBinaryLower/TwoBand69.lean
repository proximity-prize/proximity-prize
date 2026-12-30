import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalJetRank9144
import ProximityPrize.SubmissionBinaryLower.Root67
set_option Elab.async false
set_option linter.all false
section ProofsTwoBand69
set_option maxHeartbeats 1200000
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
variable {F:Type} [Field F] {S:Source F} {P D:ℕ} {h l p:F[X]}
private lemma uBF9 {b T k d:ℕ}(a:k<T)(x y:Fin (b+1) × Fin (k+1))(e:d+x.1.val*T+x.2.val=d+y.1.val*T+y.2.val) : x=y:=by
 have v : x.1.val=y.1.val:=by
  rcases lt_trichotomy x.1.val y.1.val with z|z|z
  .have u:=Nat.mul_le_mul_right T (show x.1.val+1<=y.1.val from z)
   rw[Nat.add_mul,one_mul] at u;omega
  .exact z
  .have u:=Nat.mul_le_mul_right T (show y.1.val+1<=x.1.val from z)
   rw[Nat.add_mul,one_mul] at u;omega
 rw[v] at e;exact Prod.ext (Fin.ext v) (Fin.ext (by omega))
private lemma uBF7 {b T k u d D:ℕ}(c:T+u<D)(a:b<=1 \/ D+k<2*T)(x:Fin (b+1) × Fin (u+1))(y:Fin (b+1) × Fin (k+1)) :
  d+x.1.val*T+x.2.val≠d+D+y.1.val*T+y.2.val:=by
 intro e
 by_cases z:x.1.val<=y.1.val+1
 .have r:=Nat.mul_le_mul_right T z
  rw[Nat.add_mul,one_mul] at r;omega
 have r:=Nat.mul_le_mul_right T (show y.1.val+2<=x.1.val by omega)
 rw[Nat.add_mul] at r;omega
lemma Frame.uDy9 (f:Frame S P D h l p) {d c T:ℕ}(j:S.e.natDegree=d)(yd:S.U.natDegree=P*d+T)(hd:h.natDegree=D)(hn:h≠0)(o:max d p.natDegree<=c)(b u k r M:ℕ)(ac:0<r)(ab:r<=P)(pay:d+u<=c+k)(uu:u<T)(ku:k<T)(s:T+u<D)(q:b<=1 \/ D+k<2*T)(high:D+b*(P*d+T)+k<(M+1)*r)(t:(c+k+1)*r<(b+1)*(u+1)+(b+1)*(k+1)) : Cut S M:=by
 obtain ⟨_,v⟩:=f.axes j yd (le_refl _);rw[<-j] at o
 have e0:Packed S 1 0 S.e.natDegree (1:F[X]):=by
  refine ⟨here S.e,here_deg S.e,?_⟩;intro R _ _ σ x y nil hJ hU he;rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c h:=by
  refine ⟨here S.e*C h-here p,?_,?_⟩
  .apply (natDegree_sub_le _ _).trans
   apply le_trans _ o;apply max_le_max _ (here_deg p);exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C h).le)
  intro R _ _ σ x y nil hJ hU he;rw[f.ej,eval₂_add,eval₂_mul] at hJ;simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval];change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_;rw[f.high R σ x y];linear_combination hJ
 have aa:Offers S 1 0 d 0:=⟨1,one_ne_zero,natDegree_one,j ▸ e0⟩;have big:Offers S 1 0 c D:=⟨h,hn,hd,e1⟩;let a:=Fin (b+1) × Fin (u+1);let g:=Fin (b+1) × Fin (k+1);let m (x:a):=b*(P*d)+x.1.val*T+x.2.val;let n (y:g):=b*(P*d)+D+y.1.val*T+y.2.val;let deg : a ⊕ g -> ℕ:=Sum.elim m n
 have w (i:a ⊕ g) : Offers S (1+b*0) (0+b*P) (c+k) (deg i):=by
  cases i with
  | inl x =>
    have z:=((aa.mul (v.mix b x.1)).shift x.2.val);simp only[Nat.mul_zero,Nat.add_zero] at z;simp only[zero_add] at z;simp only[deg,Sum.elim_inl,m,Nat.mul_zero,Nat.add_zero];rw[zero_add];apply z.raise;omega
  | inr y =>
    have z:=((big.mul (v.mix b y.1)).shift y.2.val);have e:D+(b*(P*d)+y.1.val*T)=b*(P*d)+D+y.1.val*T:=by omega
    rw[e] at z;simp only[deg,Sum.elim_inr,n];apply z.raise;simp only[Nat.mul_zero,Nat.add_zero];omega
 apply schedule deg w r M ac (by rw[f.len];exact ab)
 .rintro (x|x) (y|y) e
  .exact congrArg Sum.inl (uBF9 (d:=b*(P*d)) uu x y e)
  .exact False.elim (uBF7 (d:=b*(P*d)) s q x y e)
  .exact False.elim (uBF7 (d:=b*(P*d)) s q y x e.symm)
  .exact congrArg Sum.inr (uBF9 (d:=b*(P*d)+D) ku x y e)
 .rw[Nat.mul_add b] at high
  rintro (x|x)
  .have:=Nat.mul_le_mul_right T (show x.1.val<=b by omega)
   change b*(P*d)+x.1.val*T+x.2.val<_;omega
  .have:=Nat.mul_le_mul_right T (show x.1.val<=b by omega)
   change b*(P*d)+D+x.1.val*T+x.2.val<_;omega
 .simpa only[a,g,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using t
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
lemma uABo (f:Frame S P D h l p)(j:S.U.Separable)
    {M k:ℕ}(w:Witness S M)(v:M+k<S.U.natDegree)
    {b:K[X]}(db:b.natDegree<=k)(i:S.U∣S.J*b):b=0:=by
 by_contra bn
 obtain ⟨r,rp,q,qn,dq,vq⟩:=w;let R:=(S.U.map jK).roots.toFinset
 have card:R.card=S.U.natDegree:=by
  unfold R
  rw[Multiset.toFinset_card_of_nodup (nodup_roots j.map),
    <-(IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_map]
 have s:S.U.map jK≠0:=map_ne_zero f.un
 have g:S.U.map jK∣S.J.map jK*b.map jK:=by
  obtain ⟨a,ha⟩:=i;exact ⟨a.map jK,by rw[<-Polynomial.map_mul,ha,Polynomial.map_mul]⟩
 have n:q*(b.map jK)^r≠0:=mul_ne_zero qn (pow_ne_zero _ (map_ne_zero bn))
 have o (x:L) (hx:x∈R):r<=rootMultiplicity x (q*(b.map jK)^r):=by
  have ux: (S.U.map jK).eval x=0:=(mem_roots s).mp (Multiset.mem_toFinset.mp hx)
  have d:(S.J.map jK).eval x*(b.map jK).eval x=0:=by
   obtain ⟨c,ce⟩:=g;rw[<-eval_mul,ce,eval_mul,ux,zero_mul]
  apply (le_rootMultiplicity_iff n).mpr;rcases mul_eq_zero.mp d with hJ|hb
  .exact dvd_mul_of_dvd_left ((le_rootMultiplicity_iff qn).mp (vq x hJ ux)) _
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr hb) _) _
 have e:∑ _x∈R,r<=(q*(b.map jK)^r).natDegree:=
  (Finset.sum_le_sum o).trans (sum_rootMultiplicity_le_natDegree _)
 rw[Finset.sum_const,smul_eq_mul,card] at e;have m:=(natDegree_mul_le (p:=q) (q:=(b.map jK)^r));rw[natDegree_pow,natDegree_map] at m;have t: (M+1+k)*r<=S.U.natDegree*r:=Nat.mul_le_mul_right r (by omega)
 rw[add_mul (M+1),mul_comm k r] at t;have:=Nat.mul_le_mul_left r db;omega
private lemma uDKv (f:Frame S P D h l p)
    {B k c i:ℕ}(n:S.e.natDegree+i<=c+k)(o:∀ b:K[X],b.natDegree<=k -> S.U∣S.J*b -> b=0)(q:max S.e.natDegree p.natDegree<=c)(g:c+k<=B)(no:¬Witness S B) {a b:K[X]}(r:a.natDegree<=i)(db:b.natDegree<=k)(j:S.U∣a+h*b):a=0/\b=0:=by
 have m:S.e*a-p*b=S.e*(a+h*b)-S.J*b:=by rw[f.ej];ring
 have d:S.e*a-p*b=0:=by
  by_contra ne
  apply no;apply f.witness;refine ⟨1,by decide,_,ne,?_,?_⟩
  .rw[Nat.mul_one]
   exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le
     (natDegree_mul_le.trans (((Nat.add_le_add le_rfl r).trans n).trans g))
     (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_right _ _).trans q) db).trans g))))
  intro R _ _ σ x y nil hJ hU _;rw[pow_one] at nil;rw[nil,add_zero,m];obtain ⟨z,hz⟩:=j;rw[hz];change (S.e*(S.U*z)-S.J*b).eval₂ σ x=_;rw[eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,hJ,hU,zero_mul,zero_mul,mul_zero,sub_zero]
 have zero:b=0:=by
  apply o b db;rw[<-sub_eq_zero.mp (m.symm.trans d)];exact dvd_mul_of_dvd_right j _
 rw[zero,mul_zero,sub_zero] at d;exact ⟨(mul_eq_zero.mp d).resolve_left f.en,zero⟩
lemma Frame.u7a (f:Frame S P D h l p)(hd:h.natDegree=D)(c m k n r B:ℕ)(cap:S.e.natDegree+m<=c+k)(deg:m<=D+k)(ac:∀ b:K[X],b.natDegree<=k -> S.U∣S.J*b -> b=0)(t:max S.e.natDegree p.natDegree<=c)(w:c+k<=B)(af:0<r)(ag:r<=P)(high:D+k+n*S.U.natDegree<(B+1)*r)(aa:(c+k+1)*r<(n+1)*(m+1+(k+1))):Witness S B:=by
 by_contra no
 have e0:Packed S 1 0 S.e.natDegree (1:K[X]):=by
  refine ⟨here S.e,here_deg S.e,?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c h:=by
  refine ⟨here S.e*C h-here p,?_,?_⟩
  .apply (natDegree_sub_le _ _).trans
   apply le_trans _ t
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C h).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination hJ
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Fin (m+1) ⊕ Fin (k+1)
 let H:I->K[X]:=Sum.elim (fun i=> 1 * Polynomial.X^i.val) (fun i=>h*Polynomial.X^i.val)
 let R (z:Fin (n+1) × I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have ab (i:I):Packed S 1 0 (c+k) (H i):=by
  rcases i with i|i
  .exact (e0.shift i.val).raise (by omega)
  .exact (e1.shift i.val).raise (by omega)
 have pk (z:Fin (n+1) × I):Packed S 1 (n*S.ℓ) (c+k) (R z):=by
  have p1:=ab z.2
  have u:=(p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at u
  exact u
 have top (z:Fin (n+1) × I):(R z).natDegree<=D+k+n*S.U.natDegree:=by
  have dH (i:I):(H i).natDegree<=D+k:=by
   rcases i with i|i
   .simp only[H,Sum.elim_inl,one_mul,natDegree_X_pow]
    omega
   .apply natDegree_mul_le.trans
    rw[natDegree_X_pow,hd]
    omega
  have d1:=dH z.2
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add d1 ((Nat.add_le_add (Nat.mul_le_mul_left _ dv) le_rfl).trans ?_)
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
 have ae (u:Fin (n+1) × I->K) (ne:u≠0) :(∑ z,C (u z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (u (j,i))*H i
  have s (j:Fin (n+1)) (div:S.U∣W j):∀i,u (j,i)=0:=by
   let o:=row (fun z:Fin (m+1)=>u (j,Sum.inl z))
   let q:=row (fun z:Fin (k+1)=>u (j,Sum.inr z))
   have eq:W j=o+h*q:=by
    change (∑i:Fin (m+1) ⊕ Fin (k+1),C (u (j,i))*H i)=_
    rw[Fintype.sum_sum_type]
    simp only[H,Sum.elim_inl,Sum.elim_inr,one_mul,o,q,row,Finset.mul_sum]
    apply congrArg (_ + ·)
    apply Finset.sum_congr rfl
    intro i _
    ring
   rw[eq] at div
   obtain ⟨a,b⟩:=uDKv f cap ac t w no (row_deg _) (row_deg _) div
   rintro (z|z)
   .exact row_zero _ a z
   exact row_zero _ b z
  have ad (j) (d:S.U∣W j):W j=0:=by
   unfold W
   simp only[s j d,map_zero,zero_mul,Finset.sum_const_zero]
  intro zero
  have u0:(∑j:Fin (n+1),W j*v^j.val*S.U^(n-j.val))=0:=by
   rw[<-zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  have z:=uk4.layers f.un f.redU n W ad u0
  apply ne
  funext ⟨j,i⟩
  exact s j (by rw[z];exact dvd_zero _) i
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1) × I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_sum] using aa
 obtain ⟨g,gn,dg,hg⟩:=interpolateWith S R 1 (n*S.ℓ) (c+k) r _ pk top ae (by rwa[f.len]) nc
 exact no (f.witness ⟨r,af,g,gn,dg.trans_lt high,hg⟩)
end
end ProximityPrize.SubmissionBinaryLower.ucG
end UnitJointLayer70
end ProofsShiftLayer70
