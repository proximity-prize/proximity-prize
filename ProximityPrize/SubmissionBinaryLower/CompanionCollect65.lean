import ProximityPrize.SubmissionBinaryLower.CompanionNq65
import ProximityPrize.SubmissionBinaryLower.CompanionNr65
import ProximityPrize.SubmissionBinaryLower.CompanionPb65
import ProximityPrize.SubmissionBinaryLower.CompanionEb65
import ProximityPrize.SubmissionBinaryLower.CompanionQb65
import ProximityPrize.SubmissionBinaryLower.CompanionHa65
import ProximityPrize.SubmissionBinaryLower.CompanionHb65
import ProximityPrize.SubmissionBinaryLower.CompanionFour65
import ProximityPrize.SubmissionBinaryLower.CompanionQa65
import ProximityPrize.SubmissionBinaryLower.CompanionEa65
import ProximityPrize.SubmissionBinaryLower.CompanionEight65
import ProximityPrize.SubmissionBinaryLower.CompanionNs65
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
variable {exc:ℤ}
def grade65 (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w fee exc:ℤ):ℤ:=match c with
 | .pb => k+a+2*o-2*z+5*i-2*T+2*v
 | .eb => k-s+d+2*z+i
 | .qb => k-l+o-2*z+5*i+2*yy-R+v
 | .ha => if flag then 0 else 3*k-2*l-2*s+a+3*d+z+17*i-4*b+6*yy+3*v
 | .hb => 6*k-5*l+4*d-5*z+24*i-11*b+12*yy-3*R+2*H+6*v
 | .four => 13*k-3*s+8*a-22*z+62*i-26*b+7*R+16*H+6*v
 | .qa => 11*k-3*l+a+3*d-o+16*z+37*i-20*b+6*yy-R+7*T+3*v+w
 | .ea => k+a+4*d-2*o+z+3*i-2*b+H+v
 | .eight => 4*k-l-3*s+2*a-d-5*z+17*i-8*b+R+2*H
 | .ns => 2*k-l-2*s+o+8*i+2*P
 | .nr => 16*k-2*l-20*s+4*a+7*d+2*o-4*z+57*i-10*b+10*yy+P-R+5*v+2*exc
 | .nq => 7*k-3*l-6*s+a+5*d-o-z+26*i-2*b+3*P-2*R+2*w
 | _ => 0
theorem charge65 {c:Tag} {flag active:Bool} (r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)
    (p:Prior c k l s a d o i b yy P R H T v)
    (det0:BonusSite64 c flag active (k+4*H) o l a g yy R T v w fee)
    (exc0:0≤exc) (exc1:e=1→i=0→H=0→0<a→1≤exc):
    0 ≤ grade65 c flag active k l s a d o (a%2) i b yy P R H T v w fee exc := by
  cases c with
  | pb => exact local65pb r p
  | eb => exact local65eb r p
  | qb => exact local65qb r p
  | ha =>
    cases flag
    ·exact local65ha r p det0
    ·exact le_refl (0:ℤ)
  | hb => exact local65hb r p
  | four => exact local65four r p
  | qa => exact local65qa r p
  | ea => exact local65ea r p
  | eight => exact local65eight r p
  | ns => exact local65ns r p
  | nr => exact local65nr r p exc exc0 exc1
  | nq => exact local65nq r p exc exc0 exc1
  | _ => exact le_refl (0:ℤ)

end

section
open scoped Classical BigOperators
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative Companion32
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400

theorem grade65_total {F:Type} (c:Tag) (flag active:Bool) (set:Finset F) (k l s a d o z i b yy P R H T v w fee exc:F→ℤ):
    (∑ x∈set,grade65 c flag active (k x) (l x) (s x) (a x) (d x) (o x) (z x) (i x) (b x) (yy x) (P x) (R x) (H x) (T x) (v x) (w x) (fee x) (exc x))=
    grade65 c flag active (∑ x∈set,k x) (∑ x∈set,l x) (∑ x∈set,s x) (∑ x∈set,a x) (∑ x∈set,d x) (∑ x∈set,o x) (∑ x∈set,z x)
     (∑ x∈set,i x) (∑ x∈set,b x) (∑ x∈set,yy x) (∑ x∈set,P x) (∑ x∈set,R x) (∑ x∈set,H x) (∑ x∈set,T x)
     (∑ x∈set,v x) (∑ x∈set,w x) (∑ x∈set,fee x) (∑ x∈set,exc x):=by
  cases c<;>cases flag<;>cases active<;>simp only[grade65,Bool.false_eq_true,ite_false,ite_true,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]

theorem grade65_raise (c:Tag) (flag active:Bool) (k l s a d o z i b yy P R H T v w fee exc j V₀ W₀ F₀ E₀:ℤ)
    (r:0≤grade65 c flag active k l s a d o z i b yy P R H T v w fee exc) (ij:i≤j) (vv:v≤V₀) (ww:w≤W₀) (ff:fee≤F₀) (ef:exc≤E₀):
    0≤grade65 c flag active k l s a d o z j b yy P R H T V₀ W₀ F₀ E₀:=by
  cases c<;>cases flag<;>cases active<;>simp only[grade65,Bool.false_eq_true,ite_false,ite_true] at *<;>omega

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

private noncomputable def excSites64 (D:KerD45Data):Finset L:=
 (nativeExceptionalTwoSites D).map
  ⟨fun i => (algebraMap K L) (BinaryIRSProfile.domain i),fun _ _ h =>
   BinaryIRSProfile.domain.injective ((algebraMap K L).injective h)⟩
private noncomputable def fee64 (D:KerD45Data) (x:L):ℤ:=
 if x∈excSites64 D then 1 else 0
private theorem feeSum64 (D:KerD45Data) (S:Finset L):
  (∑ x∈S,fee64 D x)≤(B6407H16Total.nativeExceptional D:ℤ):=by
 unfold fee64
 rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have sub:S.filter (·∈excSites64 D)⊆excSites64 D:=
  fun _ h => (Finset.mem_filter.mp h).2
 have le:=Finset.card_le_card sub
 have eq:(excSites64 D).card=B6407H16Total.nativeExceptional D:=by
  rw[excSites64,Finset.card_map,nativeExceptionalTwoSites_fibre]
  rfl
 rw[eq] at le
 exact_mod_cast le
private theorem exceptional64 {D:KerD45Data} {x:L} (cap:∀ i,D.k i≤3)
  (n:ord x (ext (planeMap Ndom))=1)
  (lo:squarePolarAllowance D x=0) (hi:alphaThreeCredit D x=0)
  (a:0<ord x (ext (planeMap (D.gj 2)))):1≤fee64 D x:=by
 have node:∃ j:BinaryIRSProfile.Index,x=jK (BinaryIRSProfile.domain j):=by
  by_contra h
  rw[square_polar_order_locator_exterior x h] at n
  exact zero_ne_one n
 obtain ⟨j,jx⟩:=node
 rw[terminal_allowance_at jx] at lo
 rw[alphaThreeCredit_at D j x jx] at hi
 have two:D.k j=2:=by
  have ca:=cap j
  split_ifs at lo hi <;> omega
 have root:(D.gj 2).eval (BinaryIRSProfile.domain j)=0:=by
  rw[jx,extended_polynomial_order,←eq_rootMultiplicity_map (jK).injective] at a
  exact (rootMultiplicity_pos D.g2_ne_zero).mp (by omega)
 have mem:x∈excSites64 D:=Finset.mem_map.mpr
  ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,two,root⟩,jx.symm⟩
 simp only[fee64,if_pos mem,le_refl]
theorem collect65 {D:KerD45Data} {s:KerD45Syzygy D}
    {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
    (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0) (r:K[X])
    (p2:p^2=(D.gj 2*D.gj 0).derivative)
    (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
    (Rn:R≠0) (Tn:T≠0) (Φn:A.secondPhi B≠0)
    (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
     (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
    (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<504801)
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
    ∃ flag active:Bool,0≤grade63 c flag k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
     (spatialDegree v)
     (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A))
     (cap63 c flag (NativeAlphaData.bound4 D s) (distance A)) ∧
    0≤grade64 c flag active k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
     (spatialDegree v)
     (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A))
     (cap63 c flag (NativeAlphaData.bound4 D s) (distance A)) (B6407H16Total.nativeExceptional D:ℤ) ∧
    0≤grade65 c flag active k l pole a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
     (spatialDegree v)
     (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A))
     (cap63 c flag (NativeAlphaData.bound4 D s) (distance A)) (B6407H16Total.nativeExceptional D:ℤ):=by
  obtain ⟨flag,active,extra,_,limit,info⟩:=j.bonus
  refine ⟨flag,active,?_⟩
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
  constructor
  ·have row (x:L) (_:x∈set):
     0≤grade63 c flag (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
      (ord x (ext A.layer.next)) (odd x) (squarePolarAllowance D x) (b x) (ord x (ext den))
      (ord x (ext A.P)) (ord x (ext R)) (alphaThreeCredit D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra):=by
    obtain ⟨e,m,π₀,rw₀⟩:=site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
    rw[pn]
    refine charge63 (active:=active) rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j) ?_
    dsimp only[val]
    rw[sub_add_cancel]
    exact info x
   have cost:=Finset.sum_nonneg row; have form:=grade63_total c flag set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
      (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (squarePolarAllowance D) b
      (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (alphaThreeCredit D)
      (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra)
   rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw,de] at cost
   exact grade63_raise _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit
  constructor
  ·have row (x:L) (_:x∈set):
     0≤grade64 c flag active (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
      (ord x (ext A.layer.next)) (odd x) (squarePolarAllowance D x) (b x) (ord x (ext den))
      (ord x (ext A.P)) (ord x (ext R)) (alphaThreeCredit D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra) (fee64 D x):=by
    obtain ⟨e,m,π₀,me,rw₀⟩:=site64 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
    rw[pn]
    refine charge64 rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j) ?_ (by unfold fee64;split <;> decide) ?_
    ·dsimp only[val]
     rw[sub_add_cancel]
     exact info x
    ·intro he hi hv ha
     exact exceptional64 cap (me.trans he) hi hv ha
   have cost:=Finset.sum_nonneg row; have form:=grade64_total c flag active set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
      (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (squarePolarAllowance D) b
      (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (alphaThreeCredit D)
      (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra) (fee64 D)
   rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw,de] at cost
   exact grade64_raise _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit (feeSum64 D set)
  ·have row (x:L) (_:x∈set):
     0≤grade65 c flag active (val x) (-ord x (ext u)) (pole x) (ord x (ext a)) (ord x (ext B.next))
      (ord x (ext A.layer.next)) (odd x) (squarePolarAllowance D x) (b x) (ord x (ext den))
      (ord x (ext A.P)) (ord x (ext R)) (alphaThreeCredit D x) (ord x (ext T)) (ord x v) (ord x w) (ord x extra) (fee64 D x):=by
    obtain ⟨e,m,π₀,me,rw₀⟩:=site64 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j
    rw[pn]
    refine charge65 rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive x j) ?_ (by unfold fee64;split <;> decide) ?_
    ·dsimp only[val]
     rw[sub_add_cancel]
     exact info x
    ·intro he hi hv ha
     exact exceptional64 cap (me.trans he) hi hv ha
   have cost:=Finset.sum_nonneg row; have form:=grade65_total c flag active set val (fun x=> -ord x (ext u)) pole (fun x=> ord x (ext a))
      (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) odd (squarePolarAllowance D) b
      (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (alphaThreeCredit D)
      (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w) (fun x=>ord x extra) (fee64 D)
   rw[form,vs,Finset.sum_neg_distrib,us,zs,asum',fs,ls,osum,bs,ds,ps,rs,three,tsT,dv,dw,de] at cost
   exact grade65_raise _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cost slots (le_refl _) j.lc limit (feeSum64 D set)

end

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
