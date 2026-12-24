import ProximityPrize.SubmissionBinaryLower.CpTotal60
import ProximityPrize.SubmissionBinaryLower.CompanionEa63
import ProximityPrize.SubmissionBinaryLower.CompanionEight63
import ProximityPrize.SubmissionBinaryLower.CompanionFourM63
import ProximityPrize.SubmissionBinaryLower.CompanionFourU63
import ProximityPrize.SubmissionBinaryLower.CompanionHaU63
import ProximityPrize.SubmissionBinaryLower.CompanionHaX63
import ProximityPrize.SubmissionBinaryLower.CompanionHb63
import ProximityPrize.SubmissionBinaryLower.CompanionNq63
import ProximityPrize.SubmissionBinaryLower.CompanionPb63
import ProximityPrize.SubmissionBinaryLower.CompanionQa63
import ProximityPrize.SubmissionBinaryLower.CompanionQb63
import ProximityPrize.SubmissionBinaryLower.CompanionTilt63
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
def grade63 (c:Tag) (flag:Bool) (k l s a d o z i b yy P R H T v w fee:ℤ):ℤ:=match c with
 | .ea => 2*k-l-d+o+6*i-R+2*H+v+2*w
 | .eight => 4*k-2*l-s+a+d-o-4*z+17*i-8*b+R+4*H
 | .four => if flag then 3*k-l+9*i-R+v+4*fee else 2*k-s+a+d+6*i+v
 | .ha => if flag then 2*k-2*l+a-z+10*i-b+4*fee else k-l+a+2*d-o-z+4*i+4*yy+2*v
 | .hb => 2*k-l-s+a-3*z+9*i+2*yy+H+v
 | .nq => 5*k-2*l-4*s+a+o-z+18*i-4*b+2*P+2*w
 | .pb => k+a-d+2*o-z+4*i-2*T+2*v
 | .qa => k-d+o+2*z+3*i-2*b+T
 | .qb => 2*k-l+a+2*d-o-z+9*i-3*b+4*yy+T+2*v
 | .tilt => 3*k-2*l+4*a+12*d-6*o-6*z+12*i
 | _ => 0

theorem charge63 {c:Tag} {flag:Bool} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:Prior c k l s a d o i b yy P R H T v)
    (det0:BonusSite63 c flag (k+4*H) o l a g yy R T v fee):
    0 ≤ grade63 c flag k l s a d o (a%2) i b yy P R H T v w fee := by
  cases c with
  | ea => exact r63ea r p
  | eight => exact r63eight r p
  | four =>
    cases flag
    ·exact r63fourU r p det0
    ·exact r63fourM r p det0
  | ha =>
    cases flag
    ·exact r63haX r p det0
    ·exact r63haU r p det0
  | hb => exact r63hb r p
  | nq => exact r63nq r p
  | pb => exact r63pb r p
  | qa => exact r63qa r p
  | qb => exact r63qb r p
  | tilt => exact r63tilt r p
  | _ => exact le_refl (0:ℤ)

end

section
open scoped Classical BigOperators
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative Companion32
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400

theorem grade63_total {F:Type} (c:Tag) (flag:Bool) (set:Finset F) (k l s a d o z i b yy P R H T v w fee:F→ℤ):
    (∑ x∈set,grade63 c flag (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (fee x))=
    grade63 c flag (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x) (∑ x∈set,fee x):=by
  cases c<;>cases flag<;>simp only[grade63,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem grade63_raise (c:Tag) (flag:Bool) (k l s a d o z i b yy P R H T v w fee j V₀ W₀ F₀:ℤ)
    (r:0≤grade63 c flag k l s a d o z i b yy P R H T v w fee) (ij:i≤j) (vv:v≤V₀) (ww:w≤W₀) (ff:fee≤F₀):
    0≤grade63 c flag k l s a d o z j b yy P R H T V₀ W₀ F₀:=by
  cases c<;>cases flag<;>simp only[grade63,Bool.false_eq_true,ite_false,ite_true] at *<;>omega

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
attribute [local irreducible] Ndom

private theorem nz63 (p:K[X]) (pn:p≠0):planeMap p≠0:=
  fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private noncomputable def support63 (u:G):Finset L:=
  (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private theorem sum_extension63 (u:E) (un:u≠0) (s:Finset L) (h:support63 (ext u)⊆s):
    (∑ x∈s,ord x (ext u))=spatialDegree u:=by
  rw[sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)]
  exact spatialDegree_extend jK u un

theorem collect63 {D:KerD45Data} {s:KerD45Syzygy D}
    {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
    (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
    (p2:p^2=(D.gj 2*D.gj 0).derivative)
    (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
    (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
    (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
     (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<501249)
    (cap: ∀ i,D.k i≤3)
    (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
     D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
    {c:Tag} {v w:G} (j:Pass A r c v w):
    let k:=spatialDegree (nativeDeterminantValue p q r)-4*(D.n3:ℤ)
    let l:= -spatialDegree (nativeShiftedQuotient s q r)
    let pole:ℤ:=A.secondPhiPoleDegree B
    let i:ℤ:=(D.n0+D.n1:ℕ)
    let a:ℤ:=(D.gj 2).natDegree
    let d:=spatialDegree B.next
    let o:=spatialDegree A.layer.next
    let b:ℤ:=D.n1
    let z:ℤ:=(B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
    let y:ℤ:=A.layer.den.natDegree
    ∃ flag:Bool,0≤grade63 c flag k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
     (c.route.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T) (height A) (spatialDegree R))
     (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A))
     (cap63 c flag (NativeAlphaData.bound4 D s) (distance A)):=by
  obtain ⟨flag,extra,_,limit,info⟩:=j.bonus
  refine ⟨flag,?_⟩
  let k:=nativeDeterminantValue p q r
  let u:=nativeShiftedQuotient s q r
  let a:=planeMap (D.gj 2)
  let Φ:=ext (A.secondPhi B)
  let pΦ:=(ratModel Φ).denom.roots.toFinset
  let S₁:=support63 (ext k)∪support63 (ext u)
  let S₂:=support63 (ext B.next)∪(support63 (ext A.P)∪support63 (ext a))
  let lead:=((D.gj 2).map jK).roots.toFinset
  let S₃:=(pΦ∪alphaThreeSites D)∪((orderOneSites D∪lead)∪support63 (ext A.layer.next))
  let den:=planeMap A.layer.den
  let S₄:=support63 (ext den)∪(support63 v∪((support63 (ext R)∪support63 (ext T))∪(support63 w∪support63 extra)))
  let set:=(S₁∪S₂)∪(S₃∪S₄)
  have ck:support63 (ext k)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have cu:support63 (ext u)⊆set:=
   Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have cf:support63 (ext B.next)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  have cp:support63 (ext A.P)⊆set:=Finset.subset_union_left.trans
   (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have ca:support63 (ext a)⊆set:=Finset.subset_union_right.trans
   (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have c₃:S₃⊆set:=Finset.subset_union_left.trans Finset.subset_union_right; have c₄:S₄⊆set:=Finset.subset_union_right.trans Finset.subset_union_right; have cd:support63 (ext den)⊆set:=Finset.subset_union_left.trans c₄; have cv:support63 v⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans c₄)
  have crt:support63 (ext R)∪support63 (ext T)⊆set:=
   Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans c₄))
  have cwe:support63 w∪support63 extra⊆set:=
   Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans c₄))
  have cw:support63 w⊆set:=Finset.subset_union_left.trans cwe
  have ce:support63 extra⊆set:=Finset.subset_union_right.trans cwe
  have cr:support63 (ext R)⊆set:=Finset.subset_union_left.trans crt; have tsT:=sum_extension63 T Tn set (Finset.subset_union_right.trans crt); have rs:=sum_extension63 R Rn set cr; have ct:pΦ⊆set:=Finset.subset_union_left.trans (Finset.subset_union_left.trans c₃)
  have cc:alphaThreeSites D⊆set:=Finset.subset_union_right.trans (Finset.subset_union_left.trans c₃); have co:orderOneSites D∪lead⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans c₃); have cl:support63 (ext A.layer.next)⊆set:=Finset.subset_union_right.trans (Finset.subset_union_right.trans c₃); have ks:=sum_extension63 k (native_determinant_nonzero s p q r p2 q2 r2) set ck
  have us:=sum_extension63 u (native_shifted_quotient_nonzero s p0 q r q2 r2) set cu; have fs:=sum_extension63 B.next B.next_ne set cf; have ts:=sum_neg_ord_eq_denom_degree Φ set ct; have three:=sum_three_credit D cap set cc
  have slots:=sum_allowance_le D set; have asum:=sum_extension63 a (nz63 _ D.g2_ne_zero) set ca
  have asum':(∑ x∈set,ord x (ext a))=((D.gj 2).natDegree:ℤ):=by
   dsimp only[a] at asum
   rw[spatialDegree_algebraMap] at asum
   exact asum
  let z:ℤ:=(B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
  let odd (x:L):=ord x (ext a)%2
  have osum:(∑ x∈set,odd x)=z:=by
   have h:=reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero set
    (Finset.subset_union_right.trans co)
   unfold z
   rw[h,Nat.cast_sum]
   apply Finset.sum_congr rfl
   intro x _
   dsimp only[odd,a]
   rw[extended_polynomial_order];omega
  let b:=orderOneCredit D
  have bs:(∑ x∈set,b x)=(D.n1:ℤ):=sum_one_credit D set (Finset.subset_union_left.trans co); have ls:=sum_extension63 A.layer.next A.layer.next_ne _ cl
  let pole (x:L):=((-ord x Φ).toNat:ℤ)
  have zs:(∑ x∈set,pole x)=((A.secondPhiPoleDegree B):ℤ):=by
   dsimp only[pole]
   rw[← Nat.cast_sum,ts]
   rfl
  have pn (x:L):pole x=max 0 (-ord x Φ):=by dsimp only[pole];omega
  let val (x:L):=ord x (ext k)-4*alphaThreeCredit D x
  have vs:(∑ x∈set,val x)=spatialDegree k-4*(D.n3:ℤ):=by
   dsimp only[val]
   rw[Finset.sum_sub_distrib,← Finset.mul_sum,ks,three]
  have ds:(∑ x∈set,ord x (ext den))=(A.layer.den.natDegree:ℤ):=by
   have h:=sum_extension63 den (nz63 _ A.layer.den_ne) set cd
   dsimp only[den] at h
   rwa [spatialDegree_algebraMap] at h
  have dv:(∑ x∈set,ord x v)=spatialDegree v:=
   sum_ord_eq_intDegree v set (Finset.subset_union_left.trans cv) (Finset.subset_union_right.trans cv)
  have dw:(∑ x∈set,ord x w)=spatialDegree w:=
   sum_ord_eq_intDegree w set (Finset.subset_union_left.trans cw) (Finset.subset_union_right.trans cw)
  have de:(∑ x∈set,ord x extra)=spatialDegree extra:=
   sum_ord_eq_intDegree extra set (Finset.subset_union_left.trans ce) (Finset.subset_union_right.trans ce)
  have ps:(∑ x∈set,ord x (ext A.P))=spatialDegree A.P:=by
   by_cases h:A.P=0
   ·rw[sum_ord_eq_intDegree _ _ (Finset.subset_union_left.trans cp) (Finset.subset_union_right.trans cp),
      h,map_zero]
    simp[spatialDegree]
   exact sum_extension63 A.P h set cp
  have row (x:L) (_:x∈set):
    0≤grade63 c flag (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
     (ord x (ext A.layer.next)) (odd x) (squarePolarAllowance D x) (b x) (ord x (ext den))
     (ord x (ext A.P)) (ord x (ext R)) (alphaThreeCredit D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra):=by
   obtain ⟨e,m,π₀,rw₀⟩:=site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
   rw[pn]
   refine charge63 rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j) ?_
   dsimp only[val]
   rw[sub_add_cancel]
   exact info x
  have cost:=Finset.sum_nonneg row; have form:=grade63_total c flag set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
     (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (squarePolarAllowance D) b
     (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (alphaThreeCredit D)
     (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra)
  rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw,de] at cost
  exact grade63_raise _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots j.vc j.lc limit

end

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
