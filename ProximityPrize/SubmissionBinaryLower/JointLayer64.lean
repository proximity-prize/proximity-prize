import ProximityPrize.SubmissionBinaryLower.JLinear53
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 5400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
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
private theorem remainder64 (f:Frame S P D h l p) (sep:S.U.Separable)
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

private theorem separate64 (f:Frame S P D h l p)
    {B k c:ℕ} (drop:∀ b:K[X], b.natDegree≤k → S.U∣S.J*b → b=0)
    (cc:max S.e.natDegree p.natDegree≤c) (cheap:c+k≤B)
    (no:¬Witness S B) {a b:K[X]} (da:a.natDegree≤k) (db:b.natDegree≤k)
    (div:S.U∣a+h*b):a=0∧b=0:=by
 have eq:S.e*a-p*b=S.e*(a+h*b)-S.J*b:=by rw[f.ej];ring
 have short:S.e*a-p*b=0:=by
  by_contra ne
  apply no
  apply f.witness
  refine ⟨1,by decide,_,ne,?_,?_⟩
  ·rw[Nat.mul_one]
   exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le
     (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_left _ _).trans cc) da).trans cheap))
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

theorem Frame.layer66 (f:Frame S P D h l p)
    (hd:h.natDegree=D) (c k n r B:ℕ)
    (drop:∀ b:K[X], b.natDegree≤k → S.U∣S.J*b → b=0)
    (cc:max S.e.natDegree p.natDegree≤c)
    (cheap:c+k≤B) (pos:0<r) (low:r≤P)
    (high:D+k+n*S.U.natDegree<(B+1)*r)
    (count:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 by_contra no
 have e0:Packed S 1 0 c (1:K[X]):=by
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
  rw[f.high R σ x y]
  linear_combination hJ
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e^S.ℓ).natDegree≤S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool × Fin (k+1)
 let H (i:I):K[X]:=pick 1 h i.1 * Polynomial.X^i.2.val
 let R (z:Fin (n+1) × I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have pk (z:Fin (n+1) × I):Packed S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:Packed S 1 0 c (pick 1 h z.2.1):=by unfold pick;split;exact e0;exact e1
  have p1:Packed S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:= (p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[←add_mul,Nat.add_sub_of_le (show z.1.val≤n by omega)] at u
  exact u
 have top (z:Fin (n+1) × I):(R z).natDegree≤D+k+n*S.U.natDegree:=by
  have d0:(pick (1:K[X]) h z.2.1).natDegree≤D:=by unfold pick;split;simp;exact hd.le
  have d1:(H z.2).natDegree≤D+k:=natDegree_mul_le.trans
    (Nat.add_le_add d0 (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add d1 ((Nat.add_le_add (Nat.mul_le_mul_left _ dv) le_rfl).trans ?_)
  rw[←add_mul,Nat.add_sub_of_le (show z.1.val≤n by omega)]
 have inj (u:Fin (n+1) × I→K) (ne:u≠0) :(∑ z,C (u z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (u (j,i))*H i
  have red (j:Fin (n+1)) (div:S.U∣W j):∀i,u (j,i)=0:=by
   let B0 (i:Bool):=row (fun z:Fin (k+1)=>u (j,i,z))
   have eq:W j=B0 true+h*B0 false:=by
    change (∑i:Bool × Fin (k+1),C (u (j,i))*H i)=_
    rw[Fintype.sum_prod_type,Fintype.sum_bool]
    simp only[H,pick,ite_true,Bool.false_eq_true,ite_false,one_mul,B0,row,Finset.mul_sum]
    apply congrArg (_ + ·)
    apply Finset.sum_congr rfl
    intro i _
    ring
   rw[eq] at div
   obtain ⟨a,b⟩:=separate64 f drop cc cheap no (row_deg _) (row_deg _) div
   rintro ⟨i,z⟩
   cases i
   ·exact row_zero _ b z
   exact row_zero _ a z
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
  have z:=Pole53.layers f.un f.redU n W pass u0
  apply ne
  funext ⟨j,i⟩
  exact red j (by rw[z];exact dvd_zero _) i
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1) × I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using count
 obtain ⟨g,gn,dg,hg⟩:=interpolateWith S R 1 (n*S.ℓ) (c+k) r _ pk top inj (by rwa[f.len]) nc
 exact no (f.witness ⟨r,pos,g,gn,dg.trans_lt high,hg⟩)

theorem Frame.layer64 (f:Frame S P D h l p) (sep:S.U.Separable)
    (hd:h.natDegree=D) {M:ℕ} (w:Witness S M) (c k n r B:ℕ)
    (cc:max S.e.natDegree p.natDegree≤c) (room:M+k<S.U.natDegree)
    (cheap:c+k≤B) (pos:0<r) (low:r≤P)
    (high:D+k+n*S.U.natDegree<(B+1)*r)
    (count:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 apply f.layer66 hd c k n r B ?_ cc cheap pos low high count
 intro b db div
 exact remainder64 f sep w room db div

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
