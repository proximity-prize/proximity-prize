import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
import ProximityPrize.SubmissionBinaryLower.ZSmallPrice63
import ProximityPrize.SubmissionBinaryLower.WindowCharge48
import ProximityPrize.SubmissionBinaryLower.Z45OuterExteriorJetCap1_6430
import ProximityPrize.SubmissionBinaryLower.ZGlobal60
import ProximityPrize.SubmissionBinaryLower.WallMass12868
set_option Elab.async false
set_option linter.all false
section Z45StrongRoomGeometry
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
open ProximityPrize.SubmissionBinaryLower
open uqc ubQ umy

namespace ProximityPrize.SubmissionBinaryLower.ujy

theorem strongerLocalRoom (a j h d r n m v u w p:ℕ)
    (nn:n≤1) (mm:m≤1) (vv:v≤1) (tr:v=1→16≤h) (trJ:v=1→16≤j)
    (grad:2*a+10*u+j=5*w+12*n+8*m) (four:j%4=0) (dev:d%2=0)
    (lead:a≤n+m+h) (other:m=0→h=0→uACo a j)
    (slim:n=0→m=0→h=1→0<j→a=0)
    (der:h+m≤d+1)
    (unit:m=0→h≤1→0<j→d=0)
    (hi:p≤4∨p=8∨p=16) (div:d=0→(p=8→8∣j)∧(p=16→16∣j)) (extra:p=16→d≠2)
    (direct:h+m<d→j=h+m) (loss:j+d≤r+p):
    20*j+1320*v≤160*n+320*m+80*h+25*r:=by
  have ph:p≤16:=by clear * - hi;omega
  by_cases hv:v=1
  · have ht:=tr hv
    have hj:=trJ hv
    clear * - ht hj hv loss ph der dev
    omega
  have vz:v=0:=by omega
  by_cases met:m=1
  · clear * - ph loss met vz
    omega
  have m0:m=0:=by omega
  by_cases jp:j=0
  · simp [jp,vz]
  have pos:0<j:=by omega
  by_cases h0:h=0
  · have hd:=unit m0 (by omega) pos
    obtain ⟨d8,d16⟩:=div hd
    rcases other m0 h0 with ne|⟨dv,q,eq⟩
    · clear * - ne lead four nn m0 h0 pos
      omega
    have a0:a=0:=by omega
    clear * - vz hi a0 eq d8 d16 loss pos
    rcases hi with hp|hp|hp
    · omega
    · have h8:=d8 hp
      omega
    · have h16:=d16 hp
      omega
  by_cases h1:h=1
  · have hd:=unit m0 (by omega) pos
    obtain ⟨d8,d16⟩:=div hd
    have a0:=fun e=>slim e m0 h1 pos
    clear * - vz grad nn h1 m0 hi a0 d8 d16 loss four pos lead
    rcases hi with hp|hp|hp
    · omega
    · have h8:=d8 hp
      by_cases hn:n=0
      · have:=a0 hn;omega
      omega
    · have h16:=d16 hp
      by_cases hn:n=0
      · have:=a0 hn;omega
      omega
  by_cases dt:h+m<d
  · have hd:=direct dt
    clear * - hd m0 vz
    omega
  clear * - dt m0 vz h0 h1 hi extra loss der dev
  by_cases hp:p=16
  · have:=extra hp
    omega
  omega

open Polynomial ucw ucG ufC
open scoped BigOperators Classical
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open ubQ

private theorem uCc7 {F:Type*} [Field F] [CharP F 2] {J D:F[X]} {x:F}
  (jn:J≠0) (dn:D≠0) (four:4∣J.rootMultiplicity x) (hz:hasseD 2 J D=0)
  (two:D.rootMultiplicity x=2):False:=by
 obtain ⟨U,hU⟩:=pow_rootMultiplicity_dvd J x
 have hu:U.eval x≠0:=by
  intro h
  apply (rootMultiplicity_le_iff jn x _).mp le_rfl
  rw[pow_succ]
  obtain ⟨v,hv⟩:=dvd_iff_isRoot.mpr (show IsRoot U x from h)
  exact ⟨v,hU.trans (by rw[hv,mul_assoc])⟩
 obtain ⟨d,hd⟩:=four
 let A:=(Polynomial.X-C x)^d
 have eq:J=A^(2^2)*U:=by
  unfold A
  rw[←pow_mul,show d*2^2=J.rootMultiplicity x by omega]
  exact hU
 have an:A^(2^2)≠0:=by intro n;rw[eq,n,zero_mul] at jn;contradiction
 unfold hasseD at hz
 rw[eq,u2a _ _ 2 2 (by decide),ite_eq_right (by decide:(2:ℕ)≠2^2),add_zero,
  mul_left_comm D,mul_assoc (A^_),←mul_add] at hz
 have z:hasseD 2 D U=0:=by
  unfold hasseD
  have e:=(mul_eq_zero.mp hz).resolve_left an
  linear_combination e
 have div:4∣D.rootMultiplicity x:=u7w x D U dn hu 1 (by omega) z
 omega
private theorem uDz8 (P:F[X]) (x:F) (pn:P≠0) (zero:P.rootMultiplicity x=0):P.eval x≠0:=
 fun t=>Nat.ne_of_gt ((rootMultiplicity_pos pn).mpr t) zero
theorem strongerDegreeRoom [IsAlgClosed F] (a M J B H W:F[X]) (μ:F) (s₀ s tr:Finset F)
  (hn:H≠0) (bn:B≠0) (jn:J≠0) (dn:B.derivative≠0) (mn:μ≠0)
  (eq:J=M*B.derivative+C μ*B) (jd:J.derivative=0) (bo:B=H*uhp s)
  (grad:∀ x,2*a.rootMultiplicity x+10*M.rootMultiplicity x+J.rootMultiplicity x=
    5*W.rootMultiplicity x+(if x∈s₀ then 12 else 0)+(if x∈s then 8 else 0))
  (four:∀ x,4∣J.rootMultiplicity x)
  (hit:∀ x∈tr,16≤ H.rootMultiplicity x) (domain:∀ x∈tr,M.eval x=0)
  (lead: ∀ x, a.rootMultiplicity x ≤ H.rootMultiplicity x+(if x∈s₀ then 1 else 0)+(if x∈s then 1 else 0))
  (clean:∀ x∈s,H.rootMultiplicity x=0→0<a.rootMultiplicity x)
  (other:∀ x∉s,H.rootMultiplicity x=0→uACo (a.rootMultiplicity x) (J.rootMultiplicity x))
  (slim:∀ x∉s₀,x∉s→H.rootMultiplicity x=1→0<J.rootMultiplicity x→a.rootMultiplicity x=0)
  (k:ℕ) (low:k<5) (nz:hasseD (2^k) J B.derivative≠0)
  (van:∀ i,i<k→hasseD (2^i) J B.derivative=0):
  20*J.natDegree+1320*tr.card≤160*s₀.card+320*s.card+80*H.natDegree+
    25*(hasseD (2^k) J B.derivative).natDegree:=by
 let roots:=J.roots.toFinset ∪ tr
 let num (S:Finset F) (x:F):ℕ:=if x∈S then 1 else 0
 have numle (S:Finset F) (x:F):num S x≤1:=by unfold num;split<;>decide
 have pt (x:F) (_:x∈roots):20*J.rootMultiplicity x+1320*num tr x≤
    160*num s₀ x+320*num s x+80*H.rootMultiplicity x+
    25*(hasseD (2^k) J B.derivative).rootMultiplicity x:=by
  have bv:B.rootMultiplicity x=H.rootMultiplicity x+num s x:=by
   rw[bo,rootMultiplicity_mul (mul_ne_zero hn (ulM _)),uqa]
  have d:=u6n B x dn
  have o:2^k≤4∨2^k=8∨2^k=16:=by interval_cases k<;>decide
  refine strongerLocalRoom (a.rootMultiplicity x) (J.rootMultiplicity x) (H.rootMultiplicity x) (B.derivative.rootMultiplicity x)
    ((hasseD (2^k) J B.derivative).rootMultiplicity x) (num s₀ x) (num s x) (num tr x)
    (M.rootMultiplicity x) (W.rootMultiplicity x) (2^k) (numle _ x) (numle _ x) (numle _ x)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ o ?_ ?_ ?_ (both60 x _ _ _ nz)
  ·intro hx;exact hit x (by simpa [num] using hx)
  ·intro hx
   have mem:x∈tr:=by simpa [num] using hx
   have hh:=hit x mem
   have lowB:16≤B.rootMultiplicity x:=by omega
   have lowD:15≤B.derivative.rootMultiplicity x:=by omega
   rw[le_rootMultiplicity_iff jn,eq]
   apply dvd_add
   ·rw[show (16:ℕ)=1+15 by decide,pow_add,pow_one]
    exact mul_dvd_mul (dvd_iff_isRoot.mpr (domain x mem)) ((le_rootMultiplicity_iff dn).mp lowD)
   exact dvd_mul_of_dvd_right ((le_rootMultiplicity_iff bn).mp lowB) _
  ·have e:=grad x
   unfold num
   split_ifs at *<;>exact e
  ·exact Nat.mod_eq_zero_of_dvd (four x)
  ·by_contra odd
   exact (uAcz B.derivative x dn (by omega)).1 (uAP5 B)
  ·simpa only [num,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using lead x
  ·intro hx;exact other x (by simpa [num] using hx)
  ·intro h₀ h₁
   exact slim x (by simpa [num] using h₀) (by simpa [num] using h₁)
  ·omega
  ·intro hm h0 hp
   by_contra hh
   have dz:B.derivative.eval x=0:=(rootMultiplicity_pos dn).mp (Nat.pos_of_ne_zero hh)
   have z:J.eval x=0:=(rootMultiplicity_pos jn).mp hp
   rw[eq,eval_add,eval_mul,eval_mul,dz,mul_zero,zero_add,eval_C] at z
   have be:B.IsRoot x:=(mul_eq_zero.mp z).resolve_left mn
   have pr:=(rootMultiplicity_pos bn).mpr be
   exact uAQH B x bn (by omega) dz
  ·intro dz
   have v:=uAV1 x J B.derivative jn (uDz8 _ x dn dz) k van
   exact ⟨fun e=>e ▸ v,fun e=>e ▸ v⟩
  ·intro hp he
   have kk:1<k:=by by_contra! h;interval_cases k<;>norm_num at hp
   exact uCc7 jn dn (four x) (van 1 kk) he
  ·intro hd
   let N:=B.rootMultiplicity x
   have un:=mul_ne_zero (C_ne_zero.mpr mn) bn
   have ev:(C μ*B).rootMultiplicity x=N:=by
    rw[rootMultiplicity_mul un,rootMultiplicity_C,zero_add]
   have d0:(X-C x)^(N+1)∣M*B.derivative:=dvd_mul_of_dvd_right
     ((le_rootMultiplicity_iff dn).mp (by unfold N;omega)) _
   have le:N≤J.rootMultiplicity x:=by
    rw[le_rootMultiplicity_iff jn,eq]
    exact dvd_add ((pow_dvd_pow _ (by omega:N≤N+1)).trans d0)
      ((le_rootMultiplicity_iff un).mp ev.ge)
   by_contra ne
   have high:(X-C x)^(N+1)∣J:=(le_rootMultiplicity_iff jn).mp (by unfold N at *;omega)
   rw[eq] at high
   have late:=dvd_sub high d0
   rw[add_sub_cancel_left] at late
   have:= (le_rootMultiplicity_iff un).mpr late
   omega
 have h:=Finset.sum_le_sum pt
 simp only[Finset.sum_add_distrib,←Finset.mul_sum] at h
 have count (S:Finset F):(∑ x∈roots,num S x)=(roots ∩ S).card:=by
  unfold num
  rw[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.sum_const,smul_eq_mul,mul_one]
 rw[count,count,count,Finset.inter_eq_right.mpr (show tr⊆roots from Finset.subset_union_right),
  ubQ.ujo J roots Finset.subset_union_left] at h
 have a1:=ubQ.uj9 a roots
 have a2:=ubQ.uj9 H roots
 have a3:=ubQ.uj9 (hasseD (2^k) J B.derivative) roots
 have a4:=Finset.card_le_card (show roots ∩ s₀⊆s₀ from Finset.inter_subset_right)
 have a5:=Finset.card_le_card (show roots ∩ s⊆s from Finset.inter_subset_right)
 omega
private theorem bad60 (j k:ℕ) (lo:5≤k) (hi:k<8) (dj:2^k∣j) (cl:uACn 1 j):2^k+64≤j:=by
 obtain ⟨_,w,_,e,g,_⟩:=cl
 interval_cases k<;>norm_num at dj ⊢<;>omega
theorem strongerJetRoom [IsAlgClosed F] (price:uAQy F)
  (M a H W:F[X]) (μ:F) (s₀ s:Finset F) (h:ℕ)
  (mn:M≠0) (hn:H≠0) (nn:μ≠0)
  (lin: ∀ i,M.coeff i≠0 → ∃ k:ℕ,i=2^k)
  (md:M.derivative=C μ)
  (hd:H.natDegree≤ h)
  (lead: (H*uhp s).derivative≠0 → ∀ x, a.rootMultiplicity x ≤ H.rootMultiplicity x+(if x∈s₀ then 1 else 0)+(if x∈s then 1 else 0))
  (η:BF64 →+* F) (R:Finset F) (ex v off:ℕ)
  (dirty:hasseD 2 (M*(H*uhp s)).derivative (H*uhp s).derivative=0 →
    ∀ x∈s,x∉R→4≤(H*uhp s).rootMultiplicity x)
  (split:M=linear η low6+(linear η high6)^(2^8))
  (deg:M.natDegree=2097152) (small:s.card+h≤424000)
  (room:160*s₀.card+350*s.card+110*h<20*M.natDegree+1320*v)
  (exc:Finset F) (eCount:exc.card=ex)
  (two:2*s.card+2*ex+16*v+4*off≤2*(s.filter fun x=>H.rootMultiplicity x=0).card+h)
  (strong:hasseD 2 (M*(H*uhp s)).derivative (H*uhp s).derivative=0→
   3*s.card+2*ex+16*v+4*off≤3*(s.filter fun x=>H.rootMultiplicity x=0).card+h)
  (triples:Finset F) (cnt:triples.card=v) (dis:Disjoint s triples)
  (hit3: ∀ x∈triples,16≤ H.rootMultiplicity x)
  (outside:Finset F) (count:outside.card=off) (away:Disjoint ((s ∪ exc) ∪ triples) outside)
  (hit4:∀ x∈outside,4≤H.rootMultiplicity x)
  (grad:∀ x,2*a.rootMultiplicity x+10*M.rootMultiplicity x+(M*(H*uhp s)).derivative.rootMultiplicity x=
    5*W.rootMultiplicity x+(if x∈s₀ then 12 else 0)+(if x∈s then 8 else 0))
  (four:∀ x,4∣(M*(H*uhp s)).derivative.rootMultiplicity x)
  (ones:∀ x∈s,H.rootMultiplicity x=0→a.rootMultiplicity x=1)
  (slim:∀ x∉s₀,x∉s→H.rootMultiplicity x=1→0<(M*(H*uhp s)).derivative.rootMultiplicity x→a.rootMultiplicity x=0)
  (hit: ∀ x∈R,M.eval x=0∧(H*uhp s).eval x=0∧(H*uhp s).derivative.eval x≠0)
  (sepExc:Disjoint s exc) (sepTriple:Disjoint exc triples)
  (support:∀ x,(H*uhp s).eval x=0→(H*uhp s).derivative.eval x≠0→M.eval x=0)
  (domain:∀ x∈(s ∪ exc) ∪ triples,M.eval x=0)
  (first: ∀ x∈s ∪ exc,x∉R→(H*uhp s).eval x=0∧(H*uhp s).derivative.eval x=0)
  (jn:(M*(H*uhp s)).derivative≠0)
  (one: ∀ x∈s,H.rootMultiplicity x=0 →
   uACn (a.rootMultiplicity x) ((M*(H*uhp s)).derivative.rootMultiplicity x))
  (other: ∀ x ∉ s,H.rootMultiplicity x=0 →
   uACo (a.rootMultiplicity x) ((M*(H*uhp s)).derivative.rootMultiplicity x)):
  (s.card+2*ex+16*v+2*off≤512+h ∧ 2*s.card+2*ex+16*v+2*off≤1024+h ∧ 3*s.card+2*ex+16*v+2*off≤1536+h)∨93*s.card+32*(2*ex+16*v+4*off)≤35*h:=by
 let clean:=s.filter fun x=> H.rootMultiplicity x=0
 let B:=H*uhp s
 let J:=(M*B).derivative
 have bn:B≠0:=mul_ne_zero hn (ulM s)
 have bd:B.natDegree≤ s.card+h:=by
  unfold B
  rw[natDegree_mul hn (ulM _),urI]
  omega
 have eq:J=M*B.derivative+C μ*B:=by rw[←md,add_comm];exact derivative_mul
 have sd:(C μ*B).natDegree≤ s.card+h:=by
  rw[natDegree_mul (C_ne_zero.mpr nn) bn,natDegree_C,zero_add];exact bd
 have cap (i:ℕ):=uCcw M J B.derivative (C μ*B) i lin eq (s.card+h)
  ((natDegree_derivative_le B).trans ((Nat.sub_le _ _).trans bd)) sd
 have good: ∀ x∈clean,uACn (a.rootMultiplicity x) (J.rootMultiplicity x) ∧
    B.derivative.eval x≠0:=by
  intro x hx
  obtain ⟨hs,hx⟩:=Finset.mem_filter.mp hx
  refine ⟨one x hs hx,uAQH B x bn ?_⟩
  rw[rootMultiplicity_mul bn,hx,uqa,ite_eq_left hs]
 have dep:=(natDegree_derivative_le B).trans ((Nat.sub_le _ _).trans bd)
 change 2*s.card+2*ex+16*v+4*off≤2*clean.card+h at two
 by_cases db:B.derivative≠0
 swap
 ·have dz:B.derivative=0:=of_not_not db
  have cz:clean.card=0:=by
   apply Finset.card_eq_zero.mpr
   apply Finset.eq_empty_iff_forall_notMem.mpr
   intro x hx
   exact (good x hx).2 (by rw[dz,eval_zero])
  have gold:=strong (by
   change hasseD 2 J B.derivative=0
   rw[dz]
   simp [hasseD])
  change 3*s.card+2*ex+16*v+4*off≤3*clean.card+h at gold
  left
  omega
 have jl:M.natDegree+B.derivative.natDegree≤ J.natDegree:=by
  rw[eq,natDegree_add_eq_left_of_natDegree_lt (by rw[natDegree_mul mn db];linarith only[sd,deg,small,Nat.zero_le B.derivative.natDegree]),
   natDegree_mul mn db]
 have pay3 (x:F) (hx:x∈triples):16≤ B.rootMultiplicity x:=by
  unfold B
  rw[rootMultiplicity_mul bn]
  exact (hit3 x hx).trans (Nat.le_add_right _ _)
 have pay4 (x:F) (hx:x∈outside):4≤B.rootMultiplicity x:=by
  unfold B
  rw[rootMultiplicity_mul bn]
  exact (hit4 x hx).trans (Nat.le_add_right _ _)
 by_cases some:∃ k:ℕ,k<8∧hasseD (2^k) J B.derivative≠0
 ·let k:=Nat.find some
  obtain ⟨hi,nz⟩:k<8∧hasseD (2^k) J B.derivative≠0:=Nat.find_spec some
  have van (i:ℕ) (lt:i<k):hasseD (2^i) J B.derivative=0:=by
   by_contra ne
   exact Nat.find_min some lt ⟨by omega,ne⟩
  by_cases low:k<5
  ·have cut:=strongerDegreeRoom a M J B H W μ s₀ s triples hn bn jn db nn eq (uAP5 _) rfl
    grad four hit3 (fun y hy=>domain y (Finset.mem_union_right _ hy)) (lead db) (fun y hy hh=>(one y hy hh).1) other slim k low nz van
   have d:=cap (2^k)
   clear * - room cut jl d dep hd cnt
   omega
  right
  have pay (y:F) (hy:y∈clean):64≤(hasseD (2^k) J B.derivative).rootMultiplicity y:=by
   have dv:=uAV1 y J B.derivative jn (good y hy).2 k van
   have cl:=(good y hy).1
   obtain ⟨m,o⟩:=Finset.mem_filter.mp hy
   rw[ones y m o] at cl
   have c:=bad60 _ k (by omega) hi dv cl
   have r:=uCcv y J B.derivative _ nz
   clear * - c r;omega
  have mass:=(Finset.sum_le_sum pay).trans ((ubQ.uj9 _ clean).trans (cap _))
  rw[Finset.sum_const,smul_eq_mul] at mass
  have gold:=strong (van 1 (by omega))
  change 3*s.card+2*ex+16*v+4*off≤3*clean.card+h at gold
  clear * - gold dep mass
  omega
 push Not at some
 have disAll:Disjoint (s ∪ exc) triples:=Finset.disjoint_union_left.mpr ⟨dis,sepTriple⟩
 have paid:=uCDL price η M B J B.derivative μ split deg jn mn nn h s R triples exc sepExc disAll
  outside away pay4 bn rfl pay3 bd small (uAP5 B) eq some hit (dirty (some 1 (by decide))) support domain first
 rcases paid with none|paid
 ·have cz:clean.card=0:=by
   apply Finset.card_eq_zero.mpr
   apply Finset.eq_empty_iff_forall_notMem.mpr
   intro x hx
   have nx:x∈R:=by
    by_contra hh
    exact (good x hx).2 (first x (Finset.mem_union_left _ (Finset.mem_filter.mp hx).1) hh).2
   exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨x,nx⟩)) none
  have gold:=strong (some 1 (by decide))
  change 3*s.card+2*ex+16*v+4*off≤3*clean.card+h at gold
  left
  omega
 left
 rwa [count,eCount,cnt] at paid
end
end ProximityPrize.SubmissionBinaryLower.ujy
namespace ProximityPrize.SubmissionBinaryLower.umy
open uqc ufC
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucn
open ubY ubY.ubN ubY.ubh
open ucP ucB ueD ujV
open ubQ
open scoped Classical BigOperators
set_option maxHeartbeats 720000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
theorem strongerLeadBound {D:ubN} (S:ubh D)
  (mid:D.gj 1=0)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom) ^ 3*R ^ 4+(planeMap Ndom) ^ 4*T ^ 4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (h:ℕ) (upper:8*(D.W_F-5242874)+12*D.n0+7*D.n1≤h+2097176)
  (small:D.n1+h≤424000) (room:12*(D.W_F-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+160*D.n3)
  (triples:(ufV D 3).card=D.n3) (hit:∀ x∈ufV D 3,16≤H.rootMultiplicity x)
  (bd:(H*uhp (ufV D 1)).derivative≠0):
  ∀ x:L, ((D.gj 2).map ι).rootMultiplicity x ≤ H.rootMultiplicity x+
    (if x∈ufV D 0 then 1 else 0)+(if x∈ufV D 1 then 1 else 0):=by
 have loc:=umy.uCTo (D:=D) S mid R T normal hn eq h upper small room triples hit bd
 intro x
 have hh:((D.gj 2).map ι).rootMultiplicity x≤
     (uhp (ufV D 0)).rootMultiplicity x+(H*uhp (ufV D 1)).rootMultiplicity x:=by
  by_cases hx:∃ i:I,ufu i=x
  ·obtain ⟨i,rfl⟩:=hx
   have hmap_ne:∀ p:K[X],p≠0 → p.map ι≠0 :=
    fun p hp => (Polynomial.map_ne_zero_iff ι.injective).mpr hp
   have hnode:ufu i=ι (BinaryIRSProfile.domain i):=rfl
   have hm0:(Ndom.map ι).rootMultiplicity (ufu i)=1:=uup i
   have hL:(X-C (ufu i)) ^ (2*D.k i)∣((D.A0sh (D.y i) 0).comp (X ^ 2)).map ι:=by
    rw[hnode]
    simpa only [Fin.val_zero,Nat.sub_zero] using
     u8D (D.upQ i 0).1
   have hC_dvd:(X-C (ufu i)) ^ (2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι:=by
    have hrec:=u2U D mid i
    have heq:D.gj 2*C (D.y i) ^ 4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i) ^ 4):=by
     rw[← map_pow]; ring
    rw[heq] at hrec
    have hm:=_root_.map_dvd (Polynomial.mapRingHom ι) hrec
    rw[hnode]
    simpa only [Polynomial.coe_mapRingHom,Polynomial.map_pow,
     Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hm
   have hCne:(D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι≠0 :=
    hmap_ne _ (uoi S mid (D.y i)).2.2.2.1
   have hCge:2*D.k i-1≤((D.gj 0+D.gj 2*C ((D.y i) ^ 4)).map ι).rootMultiplicity (ufu i) :=
    (Polynomial.le_rootMultiplicity_iff hCne).mpr hC_dvd
   by_cases hh:D.k i=0
   ·refine loc (ufu i) (D.y i) 0 0 ?_ ?_ ?_
    ·rw[hm0,uxS,uxS,hh]
     exact Or.inr (Or.inl (by decide))
    ·omega
    ·rw[pow_zero];exact one_dvd _
   by_cases ht:D.k i=1
   ·refine loc (ufu i) (D.y i) 1 2 ?_ ?_ ?_
    ·rw[hm0,uxS,uxS,ht]
     exact Or.inr (Or.inr (Or.inl (by decide)))
    ·omega
    ·exact (pow_dvd_pow _ (by omega)).trans hL
   refine loc (ufu i) (D.y i) 3 4 ?_ ?_ ?_
   ·rw[hm0,uxS,uxS,ite_eq_right hh,ite_eq_right ht]
    exact Or.inr (Or.inr (Or.inr (by decide)))
   ·omega
   ·exact (pow_dvd_pow _ (by omega)).trans hL
  push Not at hx
  have nz (k:ℕ):x∉ufV D k:=by
   intro h
   obtain ⟨i,_,he⟩:=Finset.mem_map.mp h
   exact hx i he
  refine loc x 0 0 0 ?_ ?_ ?_
  ·rw[u5P x hx,uqa,uqa,ite_eq_right (nz 0),ite_eq_right (nz 1)]
   exact Or.inl (by decide)
  ·omega
  ·rw[pow_zero];exact one_dvd _
 rw [uqa,rootMultiplicity_mul (mul_ne_zero hn (ulM _)),uqa] at hh
 omega
end ProximityPrize.SubmissionBinaryLower.umy

namespace ProximityPrize.SubmissionBinaryLower.ujy
open uqc ufC
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucn
open ubY ubY.ubN ubY.ubh
open ucP ucB ueD ujV
open ubQ
open scoped Classical BigOperators
set_option maxHeartbeats 720000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
open umy
private theorem uAtH {F:Type*} [Field F] [CharP F 2] (p:F[X]) (x:F) (pn:p≠0)
  (odd:p.rootMultiplicity x%2=1):
  p.derivative≠0∧p.derivative.rootMultiplicity x+1=p.rootMultiplicity x:=by
 let m:=p.rootMultiplicity x
 let ell:=Polynomial.X-C x
 obtain ⟨g,e,gd⟩:=p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd pn x
 have gn:g.eval x≠0:=fun z=> gd (dvd_iff_isRoot.mpr z)
 have mc:(m:F)≠0:=by
  intro zero
  have d:=(CharP.cast_eq_zero_iff F 2 m).mp zero
  have t:=Nat.mod_eq_zero_of_dvd d
  change m%2=1 at odd
  omega
 have mp:m-1+1=m:=by change m%2=1 at odd;omega
 let H:=C (m:F)*g+ell*g.derivative
 have Hx:H.eval x≠0:=by
  simpa [H,ell,eval_add,eval_mul] using (mul_ne_zero mc gn)
 have Hn:H≠0:=fun z=> Hx (by simp[z])
 have h:p.derivative=ell^(m-1)*H:=by
  rw[e,derivative_mul,derivative_X_sub_C_pow]
  change C (m:F)*ell^(m-1)*g+ell^m*g.derivative=_
  conv_lhs=> arg 2;arg 1;rw[←mp,pow_succ]
  unfold H
  ring
 have en:p.derivative≠0:=by
  rw[h]
  exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) Hn
 refine ⟨en,?_⟩
 rw[h,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) Hn),
  rootMultiplicity_eq_zero Hx]
 change ((Polynomial.X-C x)^(m-1)).rootMultiplicity x+0+1=m
 rw[rootMultiplicity_X_sub_C_pow,add_zero,mp]
private theorem uA93 {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (cap: ∀ i,D.k i≤3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (i:I) (hk:D.k i=1):H.rootMultiplicity (ufu i)≠1:=by
 intro small
 have hmap_ne: ∀ p:K[X],p≠0→p.map ι≠0:=
  fun p hp=> (Polynomial.map_ne_zero_iff ι.injective).mpr hp
 have hu:=u1L S mid R T normal (D.y i) (ufu i)
 dsimp only at hu
 have hM:(Ndom.map ι).rootMultiplicity (ufu i)=1:=uup i
 rw[hM,mul_one] at hu
 obtain ⟨hmod,hm_ge,h1,hform⟩:=hu
 have hnode:ufu i=ι (BinaryIRSProfile.domain i):=rfl
 have hC_dvd:(X-C (ufu i))^(2*D.k i-1)∣(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι:=by
  have hrec:=u2U D mid i
  have heq:D.gj 2*C (D.y i)^4+D.gj 0=D.gj 0+D.gj 2*C ((D.y i)^4):=by
   rw[← map_pow];ring
  rw[heq] at hrec
  have hm:=_root_.map_dvd (Polynomial.mapRingHom ι) hrec
  rw[hnode]
  simpa only [Polynomial.coe_mapRingHom,Polynomial.map_pow,
   Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C] using hm
 have hCne:(D.gj 0+D.gj 2*C ((D.y i)^4)).map ι≠0:=
  hmap_ne _ (uoi S mid (D.y i)).2.2.2.1
 have hCge:2*D.k i-1≤((D.gj 0+D.gj 2*C ((D.y i)^4)).map ι).rootMultiplicity (ufu i):=
  (Polynomial.le_rootMultiplicity_iff hCne).mpr hC_dvd
 have hb:=mul_ne_zero hn (ulM (ufV D 1))
 have hz:=mul_ne_zero z43_mn hb
 have q:(Ndom.map ι*(H*uhp (ufV D 1))).rootMultiplicity (ufu i)=3:=by
  rw[rootMultiplicity_mul hz,hM,rootMultiplicity_mul hb,uxS,hk,small]
  decide
 have j:=(uAtH _ (ufu i) hz (by rw[q])).2
 rw[q] at j
 change (z43J D H).rootMultiplicity (ufu i)+1=3 at j
 have g:=(uzj S mid eq).2 (ufu i)
 simp only[utL,hk,one_ne_zero,↓reduceIte,hM,mul_one,add_zero,z43W] at g
 omega
private theorem uCc6 {F:Type*} [Field F] [CharP F 2] {J D:F[X]} {x:F}
  (jn:J≠0) (dn:D≠0) (four:4∣J.rootMultiplicity x) (hz:hasseD 2 J D=0)
  (two:D.rootMultiplicity x=2):False:=by
 obtain ⟨U,hU⟩:=pow_rootMultiplicity_dvd J x
 have hu:U.eval x≠0:=by
  intro h
  apply (rootMultiplicity_le_iff jn x _).mp le_rfl
  rw[pow_succ]
  obtain ⟨v,hv⟩:=dvd_iff_isRoot.mpr (show IsRoot U x from h)
  exact ⟨v,hU.trans (by rw[hv,mul_assoc])⟩
 obtain ⟨d,hd⟩:=four
 let A:=(Polynomial.X-C x)^d
 have eq:J=A^(2^2)*U:=by
  unfold A
  rw[←pow_mul,show d*2^2=J.rootMultiplicity x by omega]
  exact hU
 have an:A^(2^2)≠0:=by intro n;rw[eq,n,zero_mul] at jn;contradiction
 unfold hasseD at hz
 rw[eq,u2a _ _ 2 2 (by decide),ite_eq_right (by decide:(2:ℕ)≠2^2),add_zero,
  mul_left_comm D,mul_assoc (A^_),←mul_add] at hz
 have z:hasseD 2 D U=0:=by
  unfold hasseD
  have e:=(mul_eq_zero.mp hz).resolve_left an
  linear_combination e
 have div:4∣D.rootMultiplicity x:=u7w x D U dn hu 1 (by omega) z
 omega
private theorem uA92 {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  {H:L[X]} (hn:H≠0) (eq:uog D=uof D*H)
  (hz:hasseD 2 (z43J D H) (H*uhp (ufV D 1)).derivative=0)
  (i:I) (hk:D.k i=1):H.rootMultiplicity (ufu i)≠2:=by
 intro h
 have pm:(Ndom.map ι).rootMultiplicity (ufu i)=1:=uup i
 have hb:=mul_ne_zero hn (ulM (ufV D 1))
 have ord:(H*uhp (ufV D 1)).rootMultiplicity (ufu i)=3:=by
  rw[rootMultiplicity_mul hb,h,uxS,hk]
  decide
 obtain ⟨dn,t⟩:=uAtH _ (ufu i) hb (by rw[ord])
 obtain ⟨jn,g⟩:=uzj S mid eq
 have u:=g (ufu i)
 have c:=(u1L S mid R T normal (D.y i) (ufu i)).1
 simp only[utL,hk,one_ne_zero,↓reduceIte,pm,mul_one,add_zero,z43W] at u c
 exact uCc6 (x:=ufu i) jn dn (by omega) hz (by omega)
theorem strongerNativeRoom (price:uAQy L) {D:ubN} (S:ubh D)
  (mid:D.gj 1=0) (cap: ∀ i,D.k i≤3)
  (R T:E)
  (normal:(D.f1.map planeMap).eval (planeValue S)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (outside:Finset L) (common: ∀ x∈outside,(∀ i:I,ι (BinaryIRSProfile.domain i)≠x) ∧
   ((D.gj 2).map ι).eval x=0∧((D.gj 0).map ι).eval x=0)
  (h:ℕ) (upper:8*(D.W_F-5242874)+12*D.n0+7*D.n1≤ h+2097176)
  (low:D.n1+h≤424000)
  (room:160*D.n0+350*D.n1+110*h<41943040+1320*D.n3)
  (space:12*(D.W_F-5242874)+20*D.n0+21*(D.n1+h)<4*2097152+160*D.n3):
  (D.n1+2*ucu.nativeExceptional D+16*D.n3+2*outside.card≤512+h ∧ 2*D.n1+2*ucu.nativeExceptional D+16*D.n3+2*outside.card≤1024+h ∧ 3*D.n1+2*ucu.nativeExceptional D+16*D.n3+2*outside.card≤1536+h) ∨
   93*D.n1+32*(2*ucu.nativeExceptional D+16*D.n3+4*outside.card)≤35*h:=by
 obtain ⟨H,hn,eq⟩:=uBQT (D:=D) S mid cap R T normal
 have deg:H.natDegree≤ h:=by
  have d:=u5z D hn eq
  omega
 obtain ⟨loss,pay4⟩:=uD2A S mid R T normal hn eq outside common
 have jn:=(uzj S mid eq).1
 obtain ⟨md,nn,_⟩:=ucP.ue4
 have nn':ι (Ndom.coeff 1)≠0:=fun z=> nn (ι.injective (z.trans (map_zero ι).symm))
 have md':(Ndom.map ι).derivative=C (ι (Ndom.coeff 1)):=by
  rw[derivative_map,md,Polynomial.map_C]
 let B:=H*uhp (ufV D 1)
 have bn:B≠0:=mul_ne_zero hn (ulM _)
 have hit: ∀ x∈uAXG D H,
   (Ndom.map ι).eval x=0∧B.eval x=0∧B.derivative.eval x≠0:=by
  intro x hx
  obtain ⟨mem,h⟩:=Finset.mem_filter.mp hx
  obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp mem
  refine ⟨?_,h⟩
  exact (rootMultiplicity_pos z43_mn).mp (by change 0<(Ndom.map ι).rootMultiplicity (ι (BinaryIRSProfile.domain i));rw[uup i];decide)
 have doubled:=uAt3 S mid cap R T normal hn eq 2 (by decide) (by omega) outside.card loss
 have triples:(ufV D 3).card=D.n3:=by
  rw[ufV,Finset.card_map]
  unfold ubN.n3
  apply congrArg Finset.card
  ext i
  simp only[Finset.mem_filter,Finset.mem_univ,true_and]
  have:=cap i
  omega
 have sep:Disjoint (ufV D 1) (ufV D 3):=by
  refine Finset.disjoint_left.mpr ?_
  intro x h hx
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have:=(utL D 1 i).mp h
  have:=(Finset.mem_filter.mp hi).2
  omega
 have ht (x:L) (hx:x∈ufV D 3):16≤ H.rootMultiplicity x:=by
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have h3:=(Finset.mem_filter.mp hi).2
  have hl:=(uACm S mid cap R T normal i).1
  have hh:=uACl D hn eq i
  simp[u1M,h3] at hl hh
  omega
 let exc:=(Finset.univ.filter fun i:I=> D.k i=2 ∧
  D.f1.map (evalRingHom (BinaryIRSProfile.domain i))=0).map ufu
 have count:exc.card=ucu.nativeExceptional D:=Finset.card_map _
 have hx (x:L) (hx:x∈exc):0<((D.gj 2).map ι).rootMultiplicity x ∧
   0<H.rootMultiplicity x:=by
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have mem:=(Finset.mem_filter.mp hi).2
  constructor
  ·apply (rootMultiplicity_pos (z43_an D)).mpr
   change ((D.gj 2).map ι).eval (ι (BinaryIRSProfile.domain i))=0
   rw[eval_map_apply,uAnh D mid i mem.2,map_zero]
  ·have hl:=(uACm S mid cap R T normal i).1
   have hh:=uACl D hn eq i
   have hb:1≤ u1M D i:=by rw[u1M,ite_eq_left mem];omega
   omega
 have sepExc:Disjoint (ufV D 1) exc:=by
  refine Finset.disjoint_left.mpr ?_
  intro x h1 h2
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp h2
  have h1':=(utL D 1 i).mp h1
  have h2':=(Finset.mem_filter.mp hi).2.1
  omega
 have weighted:2*D.n1+(∑ x∈exc,H.rootMultiplicity x)+16*D.n3+4*outside.card≤
   2*((ufV D 1).filter fun x=>H.rootMultiplicity x=0).card+h:=
  doubled.trans (Nat.add_le_add_left deg _)
 have sepTriple:Disjoint exc (ufV D 3):=by
  refine Finset.disjoint_left.mpr ?_
  intro x h2 h3
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp h2
  have h3':=(utL D 3 i).mp h3
  have h2':=(Finset.mem_filter.mp hi).2.1
  omega
 have first: ∀ x∈ufV D 1 ∪ exc,x∉uAXG D H→B.eval x=0∧B.derivative.eval x=0:=by
  intro x hy miss
  have mem:x∈Finset.univ.map ufu:=by
   rcases Finset.mem_union.mp hy with h1|h2
   ·obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp h1
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
   ·obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp h2
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have xr:B.eval x=0:=by
   apply (rootMultiplicity_pos bn).mp
   unfold B
   rw[rootMultiplicity_mul bn,uqa]
   rcases Finset.mem_union.mp hy with h1|h2
   ·rw[ite_eq_left h1]; omega
   ·exact (hx x h2).2.trans_le (Nat.le_add_right _ _)
  refine ⟨xr,?_⟩
  by_contra n
  exact miss (Finset.mem_filter.mpr ⟨mem,xr,n⟩)
 have dirty (hz:hasseD 2 (z43J D H) B.derivative=0) (x:L)
   (hx:x∈ufV D 1) (miss:x∉uAXG D H):4≤B.rootMultiplicity x:=by
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
  have hk:=(Finset.mem_filter.mp hi).2
  have no:=uA93 S mid cap R T normal hn eq i hk
  have no2:=uA92 S mid R T normal hn eq hz i hk
  have zero:=(first _ (Finset.mem_union_left _ ((utL D 1 i).mpr hk)) miss).2
  have small:B.rootMultiplicity (ufu i)≠1:=fun h=>uAQH B _ bn h zero
  unfold B at small ⊢
  rw[rootMultiplicity_mul bn,uxS,hk] at small ⊢
  simp only[↓reduceIte] at small ⊢
  omega
 have top:=uDL5 S mid R T normal hn eq h upper low space triples ht
 have payExc:2*ucu.nativeExceptional D≤∑ x∈exc,H.rootMultiplicity x:=by
  have pt (x:L) (hh:x∈exc):2≤H.rootMultiplicity x:=by
   obtain ⟨a,b⟩:=hx x hh
   obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hh
   have ki:=(Finset.mem_filter.mp hi).2.1
   by_contra! small
   have z:=(top i (.inr ⟨ki,by omega⟩)).2 ki
   exact (Nat.ne_of_gt a) z
  simpa only [Finset.sum_const,smul_eq_mul,count,mul_comm] using Finset.sum_le_sum pt
 have ones (x:L) (h1:x∈ufV D 1) (hz:H.rootMultiplicity x=0):
   ((D.gj 2).map ι).rootMultiplicity x=1:=by
  have hp:=(uBQU S mid cap R T normal hn eq x h1 hz).1
  obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp h1
  have ki:=(Finset.mem_filter.mp hi).2
  exact Nat.le_antisymm (top i (.inl ⟨ki,hz⟩)).1 hp
 have slim (x:L) (h0:x∉ufV D 0) (h1:x∉ufV D 1)
   (hh:H.rootMultiplicity x=1) (hj:0<(z43J D H).rootMultiplicity x):
   ((D.gj 2).map ι).rootMultiplicity x=0:=by
  have o:B.rootMultiplicity x=1:=by
   unfold B;rw[rootMultiplicity_mul bn,uqa,ite_eq_right h1,add_zero,hh]
  have z:(z43J D H).eval x=0:=(rootMultiplicity_pos jn).mp hj
  have bz:B.eval x=0:=(rootMultiplicity_pos bn).mp (by rw[o];decide)
  change (Ndom.map ι*B).derivative.eval x=0 at z
  rw[derivative_mul,eval_add,eval_mul,bz,mul_zero,zero_add,eval_mul] at z
  have nz:=(mul_eq_zero.mp z).resolve_right (uAQH B x bn o)
  have pos:=(rootMultiplicity_pos z43_mn).mpr nz
  obtain ⟨i,rfl⟩:∃i,ufu i=x:=by
   by_contra! none
   have m:=u5P x none
   exact (Nat.ne_of_gt pos) m
  have k0:D.k i≠0:=fun v=>h0 ((utL D 0 i).mpr v)
  have k1:D.k i≠1:=fun v=>h1 ((utL D 1 i).mpr v)
  have k3:D.k i≠3:=by
   intro v
   have c:=ht _ ((utL D 3 i).mpr v)
   clear * - c hh;omega
  have k2:D.k i=2:=by have u:=cap i;clear * - k0 k1 k3 u;omega
  exact (top i (.inr ⟨k2,hh⟩)).2 k2
 have away:Disjoint ((ufV D 1 ∪ exc) ∪ ufV D 3) outside:=by
  refine Finset.disjoint_left.mpr ?_
  intro x mem out
  have none:=(common x out).1
  rcases Finset.mem_union.mp mem with mem|mem
  ·rcases Finset.mem_union.mp mem with mem|mem
   ·exact u5y none D 1 mem
   obtain ⟨i,_,e⟩:=Finset.mem_map.mp mem
   exact none i e
  exact u5y none D 3 mem
 have domain:∀ x∈(ufV D 1 ∪ exc) ∪ ufV D 3,(Ndom.map ι).eval x=0:=by
  intro x hx
  have mem:x∈Finset.univ.map ufu:=by
   rcases Finset.mem_union.mp hx with h|h
   ·rcases Finset.mem_union.mp h with h|h
    ·obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp h
     exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
    obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp h
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
   obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp h
   exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp mem
  apply (rootMultiplicity_pos z43_mn).mp
  change 0<(Ndom.map ι).rootMultiplicity (ι (BinaryIRSProfile.domain i))
  rw[uup]
  decide
 have bd:=strongerJetRoom price (Ndom.map ι) ((D.gj 2).map ι) H (z43W D) (ι (Ndom.coeff 1))
  (ufV D 0) (ufV D 1) h z43_mn hn nn' uBQW md' deg
  (umy.strongerLeadBound S mid R T normal hn eq h upper low space triples ht)
  _ (uAXG D H) (ucu.nativeExceptional D) D.n3 outside.card dirty uAXS z43_M
  (by rw[utz];exact low) (by rw[u3S,utz,z43_M];clear * - room;omega)
  exc count (by rw[utz];clear * - payExc weighted;omega) (by
   intro hz
   rw[utz]
   have r:=(uAt3 S mid cap R T normal hn eq 3 (by decide) (fun _=>hz) outside.card loss).trans
    (Nat.add_le_add_left deg _)
   unfold exc at payExc;clear * - payExc r;omega)
  (ufV D 3) triples sep ht outside rfl away pay4 (uzj S mid eq).2 (by
   intro x
   have g:=(uzj S mid eq).2 x
   have c:=(u1L S mid R T normal 0 x).1
   simp only[z43W,z43J] at g
   clear * - g c
   split_ifs at g <;> omega) ones slim
  hit sepExc sepTriple (uCan S mid R T normal hn eq h upper low space triples ht) domain first jn (uBQU S mid cap R T normal hn eq) (uD17 S mid R T normal hn eq)
 simp only[utz] at bd
 exact bd
end ProximityPrize.SubmissionBinaryLower.ujy
end Z45StrongRoomGeometry

section UnitGroupOfShallow45
section
namespace ProximityPrize.SubmissionBinaryLower.ucb
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open ubl (wY Ndom)
open ubi ubw ucZ ucK
open udD (G_val)
open ubY ubQ uby ujF
open udR ucF
open udj (three regular)
open ucg (count ueQ)
open ucu (exceptionalCount)
open ucB (planeMap planeValue)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5700
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q}
variable {S:Finset K} {P:K→ K[X]} {Az:K→ Finset I} {z:K}
private theorem vcap49 {e v:ℕ} (h:e+3*v≤289394):e+3*v≤289395∧v≤96465:=by omega
theorem uCiE (price:ujy.uAQv (AlgebraicClosure K)) (hq:q=1∨q=2) (window:ResidualWindow f)
  (geom:Geometry f) (derivativeGate:ujF.DerivativeGate f)
  (plane:f.WF-5242874+2*(count f.k 0+count f.k 1)≤531379)
  (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
  (gap: ∀ z∈S,G_val f.WF f.k (Az z)<83001)
  (hz:z∈S) (d:NativeAt f z (P z) (Az z)) (low:LowRepresentative d)
  (s:ubh d.D) (mid:d.D.gj 1=0) (clean:MiddleStable f z)
  (R T:E) (normal:(d.D.f1.map planeMap).eval (planeValue s)/planeMap (d.D.gj 2) =
    (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (den:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) den)
  (stable:(denominator (d.D.gj 2)).natDegree=den.natDegree):
  FamilyPayment u₀ u₁ q S P Az (uhT q):=by
 by_cases large:1000000<S.card
 ·have ev:=uqZ window
  have agreement (t:K) (ht:t∈S):ueX.A6430≤(Az t).card:=by
   obtain ⟨u⟩:=native t ht
   rw[←u.fitSet]
   exact u.D.hAz_card
  have cap (i:I):f.k i≤3:=d.orders ▸ low.orderCap i
  have counts:=ueQ d cap
  have nn0:=counts.1
  have nn1:=counts.2.1
  have nn3:d.D.n3=(three f).card:=counts.2.2.2
  have nw:=d.weight
  have wl:=window.lower
  have ne:=ucu.uss d
  have basic:=uqc.uD2K s mid low.orderCap R T normal
  let h:=8*(d.D.W_F-5242874)+12*d.D.n0+7*d.D.n1-2097176
  have co:(h:ℤ)=8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176:=by
   have hw:5242874≤d.D.W_F:=by rw[d.weight];exact wl
   unfold h
   clear * - hw basic
   omega
  by_cases spaceBig:8388608+160*(d.D.n3:ℤ)≤12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))
  ·obtain ⟨Q,F,qn,qd,exc,seed,wt,van,deficit⟩:=
    uAQd.uAGi hq f window.lower
     (le_trans window.weightCap (by decide)) window.height
     plane derivativeGate (vcap49 ev).1 (vcap49 ev).2 geom S P Az native agreement gap hz d low s mid clean
     R T normal spaceBig den red stable large
   have ticket:SliceTicket u₀ u₁ q (S \ F) P Az (5929000000000000000*q):=
    SliceTicket.lineOrder Q 2452 15498 (406650640*q) 16753174709 382608762
     (uAQd.u7Y q)
     (uAQd.uAhd q hq) qn qd seed wt
     (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
     (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
   refine ⟨F,1,fun _=> S \ F,fun _=> 5929000000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
   ·intro v hv
    by_cases he:v∈F
    ·exact Finset.mem_union_left _ he
    ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hv,he⟩⟩)
   ·rw[Fin.sum_univ_one]
    unfold uhT escapeReserve denominatorReserve
    omega
  ·by_cases band:20971520+690*(d.D.n3:ℤ)≤110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+85*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)
   ·have wld:5242874≤d.D.W_F:=by rw[d.weight];exact wl
    have geoSpace:12*(d.D.W_F-5242874)+20*d.D.n0+21*(d.D.n1+h)<4*2097152+160*d.D.n3:=by
     clear * - spaceBig co wld
     omega
    have upper:8*(d.D.W_F-5242874)+12*d.D.n0+7*d.D.n1≤h+2097176:=by
     clear * - co wld
     omega
    have geo (outside:Finset (AlgebraicClosure K))
        (common:∀ x∈outside,(∀ i:I,ucP.ι (BinaryIRSProfile.domain i)≠x) ∧
          ((d.D.gj 2).map ucP.ι).eval x=0 ∧ ((d.D.gj 0).map ucP.ι).eval x=0):
        uAQcMid.Geo ((d.D.W_F:ℤ)-5242874) d.D.n0 d.D.n1 d.D.n3
          (ucu.nativeExceptional d.D) outside.card:=by
     unfold uAQcMid.Geo
     dsimp only
     rw[← co]
     refine ⟨by omega,?_⟩
     by_cases small:d.D.n1+h≤424000
     ·by_cases room:160*d.D.n0+350*d.D.n1+110*h<41943040+1320*d.D.n3
      ·have receipt:=ujy.strongerNativeRoom (ujy.uCWz price) s mid low.orderCap R T normal
        outside common h upper small room geoSpace
       rcases receipt with ⟨_,_,first⟩|second
       ·exact Or.inr (Or.inr (Or.inl (by omega)))
       ·exact Or.inr (Or.inr (Or.inr (by omega)))
      ·exact Or.inr (Or.inl (by omega))
     ·exact Or.inl (by omega)
    have finish (F:Finset K) (exc:F.card≤2097152*(42*q)+10000000000000000*q) (ticket:SliceTicket u₀ u₁ q (S \ F) P Az (5929000000000000000*q)):
        FamilyPayment u₀ u₁ q S P Az (uhT q):=by
     refine ⟨F,1,fun _=> S \ F,fun _=> 5929000000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
     ·intro v hv
      by_cases he:v∈F
      ·exact Finset.mem_union_left _ he
      ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hv,he⟩⟩)
     ·rw[Fin.sum_univ_one]
      unfold uhT escapeReserve denominatorReserve
      omega
    by_cases few:d.D.n1≤50000
    ·obtain ⟨Q,F,qn,qd,exc,seed,wt,van,deficit⟩:=
      uAQcLow.uAGi hq f window.lower
       (le_trans window.weightCap (by decide)) window.height
       plane derivativeGate (vcap49 ev).1 (vcap49 ev).2 geom S P Az native agreement gap hz d low s mid clean
       R T normal band den red stable large few geo
     exact finish F exc (SliceTicket.lineOrder Q 2942 18538 (444604489*q) 20048138187 362133291
      (uAQcLow.u7Y q) (uAQcLow.uAhd q hq) qn qd seed wt
      (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1))
    ·by_cases many:100000≤d.D.n1
     ·obtain ⟨Q,F,qn,qd,exc,seed,wt,van,deficit⟩:=
       uAQcHigh.uAGi hq f window.lower
        (le_trans window.weightCap (by decide)) window.height
        plane derivativeGate (vcap49 ev).1 (vcap49 ev).2 geom S P Az native agreement gap hz d low s mid clean
        R T normal band den red stable large many geo
      exact finish F exc (SliceTicket.lineOrder Q 3228 14642 (590542101*q) 15820436263 251089548
       (uAQcHigh.u7Y q) (uAQcHigh.uAhd q hq) qn qd seed wt
       (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
       (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1))
     ·obtain ⟨Q,F,qn,qd,exc,seed,wt,van,deficit⟩:=
       uAQcMid.uAGi hq f window.lower
        (le_trans window.weightCap (by decide)) window.height
        plane derivativeGate (vcap49 ev).1 (vcap49 ev).2 geom S P Az native agreement gap hz d low s mid clean
        R T normal band den red stable large (by omega) geo
      exact finish F exc (SliceTicket.lineOrder Q 3028 15778 (489018714*q) 17039577997 318091384
       (uAQcMid.u7Y q) (uAQcMid.uAhd q hq) qn qd seed wt
       (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
       (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1))
   ·have wld:5242874≤d.D.W_F:=by rw[d.weight];exact wl
    have room:110*d.D.n0+175*d.D.n1+85*h<20971520+690*d.D.n3:=by
     clear * - band co wld;omega
    have space:12*(d.D.W_F-5242874)+20*d.D.n0+21*(d.D.n1+h)<4*2097152+160*d.D.n3:=by
     clear * - spaceBig co wld;omega
    have upper:8*(d.D.W_F-5242874)+12*d.D.n0+7*d.D.n1≤h+2097176:=by
     clear * - co wld
     omega
    have lowerN:d.D.n1+h≤424000:=by
     have vcut:16*d.D.n3≤h:=by unfold h;omega
     clear * - room space vcut co wld
     omega
    let AtSite:=fun outside:Finset (AlgebraicClosure K)=>
     ∀ x∈outside,(∀ i:I,ucP.ι (BinaryIRSProfile.domain i)≠x) ∧
      ((d.D.gj 2).map ucP.ι).eval x=0∧((d.D.gj 0).map ucP.ι).eval x=0
    have bound:d.D.W_F-5242874≤428621:=by
     have hi:f.WF≤5671495:=le_trans window.weightCap (by decide)
     rw[d.weight]
     exact Nat.sub_le_sub_right hi 5242874
    have loc:=umy.uCPH s mid low.orderCap R T normal bound h upper lowerN space
    have bounds (outside:Finset (AlgebraicClosure K)) (common:AtSite outside):=
     ujy.strongerNativeRoom (ujy.uCWz price) s mid low.orderCap R T normal outside common h upper lowerN
      (by have vcut:16*d.D.n3≤h:=by unfold h;omega
          clear * - room vcut
          omega) space
    have band (outside:Finset (AlgebraicClosure K)) (common:AtSite outside):
       110*(d.D.n0:ℤ)+175*(d.D.n1:ℤ)+85*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)≤20971520+690*(d.D.n3:ℤ) ∧ 12*((d.D.W_F:ℤ)-5242874)+20*(d.D.n0:ℤ)+21*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))≤8388608+160*(d.D.n3:ℤ) ∧ 3*((d.D.W_F:ℤ)-5242874)≤3*(d.D.n0:ℤ)+4*((d.D.n1:ℤ)+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176))+4 ∧ (3*(d.D.n1:ℤ)+2*((ucu.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+2*(outside.card:ℤ)≤1536+(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176) ∨ 93*(d.D.n1:ℤ)+32*(2*((ucu.nativeExceptional d.D):ℤ)+16*(d.D.n3:ℤ)+4*(outside.card:ℤ))≤35*(8*((d.D.W_F:ℤ)-5242874)+12*(d.D.n0:ℤ)+7*(d.D.n1:ℤ)-2097176)):=by
     have pay:=bounds outside common
     clear * - pay co band spaceBig wld loc
     omega
    obtain ⟨Q,F,qn,qd,exc,seed,wt,van,deficit⟩:=
     uACz.uAGi hq f window.lower
      (le_trans window.weightCap (by decide)) window.height
      plane derivativeGate (vcap49 ev).1 (vcap49 ev).2 geom S P Az native agreement S (Finset.Subset.refl _)
      (by intro t ht;norm_num) gap
      hz d low s mid clean R T normal band den red stable large
    have ticket:SliceTicket u₀ u₁ q (S \ F) P Az (5926000000000000000*q):=
     SliceTicket.lineOrder Q 2072 15874 (600551550*q) 16814915795 266496980
      (uACz.u7Y q)
      (by rcases hq with rfl | rfl<;>decide +kernel) qn qd seed wt
      (fun z hz=> van z (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2)
      (fun z hz=> deficit z (Finset.mem_sdiff.mp hz).1)
    refine ⟨F,1,fun _=> S \ F,fun _=> 5926000000000000000*q,fun _=> Finset.sdiff_subset,?_,fun _=> ticket,?_⟩
    ·intro v hv
     by_cases he:v∈F
     ·exact Finset.mem_union_left _ he
     ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hv,he⟩⟩)
    ·rw[Fin.sum_univ_one]
     unfold uhT escapeReserve denominatorReserve
     omega
 ·refine ⟨S,0,Fin.elim0,Fin.elim0,fun i=> Fin.elim0 i,Finset.subset_union_left,fun i=> Fin.elim0 i,?_⟩
  simp only[Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  unfold uhT escapeReserve denominatorReserve
  omega
end
section
open ubl (wY N)
open ubi ubw ucq ubY
open ucZ ucK ucz umH ucV
open ubx (A linePow ufs)
open ukA (uep)
open ukB (usp u06)
open udD (G_val u8Y uxs
 uqg uvk)
open ueK (exceptional leading leading_ne usK ura uqz)
open uwP (pivot uAWC uAWB)
open scoped Classical BigOperators
set_option maxHeartbeats 260000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
open ucD ucP udk ucn
variable {u₀ u₁:I→ K} {q:ℕ} {f:Model u₀ u₁ q} {z:K} {P:K[X]} {Az:Finset I}
private theorem odd44 (D:ubN) (x:K):
  (D.f0.map (evalRingHom x)).coeff 3=(D.gj 1).derivative.eval x ∧
  (D.f0.map (evalRingHom x)).coeff 5=(D.gj 2).derivative.eval x:=by
 have b:D.f0.coeff 3=(D.Bj 1).comp (X^2):=D.uqE 1
 have a:D.f0.coeff 5=(D.Bj 2).comp (X^2):=D.uqE 2
 rw[coeff_map,coeff_map,ulj,ulj,b,a]
 exact ⟨rfl,rfl⟩
private theorem uATA (v:K[X]) (x:K) (n:v≠0) (h:2≤ v.rootMultiplicity x):
  v.eval x=0∧v.derivative.eval x=0:=by
 refine ⟨(rootMultiplicity_pos n).mp (by omega),?_⟩
 by_cases z:v.derivative=0
 ·rw[z,eval_zero]
 have r:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero v x z
 exact (rootMultiplicity_pos z).mp (by omega)
private theorem uBNu (D:ubN) (x y:K)
  (a:(D.gj 2).eval x=0) (b:(D.gj 1).eval x=0)
  (low:((shiftBi x y D.f1).coeff 0).coeff 0=0):
  D.f1.map (evalRingHom x)=0:=by
 have c:D.f1.map (evalRingHom x)=C ((D.gj 0).eval x):=by
  rw[D.umE,Fin.sum_univ_three]
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,Polynomial.map_add,Polynomial.map_mul,
   Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,Polynomial.coe_evalRingHom,a,b]
  simp
 have z:(residue (shiftBi x y D.f1)).coeff 0=0:=by
  rw[residue,coeff_map,Polynomial.coe_evalRingHom,←coeff_zero_eq_eval_zero,low]
 rw[urd,c,taylor_C,coeff_C_zero] at z
 rw[c,z,Polynomial.C_0]
noncomputable def shallowOnes {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i=> f.k i=1∧exceptional f i ∧
  (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0
theorem uir {i:I}:
  i∈shallowOnes f↔f.k i= 1∧exceptional f i ∧
  (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0:=by
 simp only[shallowOnes,Finset.mem_filter,Finset.mem_univ,true_and]
theorem uAzw (d:NativeAt f z P Az) (i:I) (two:d.D.k i=1)
  (bn:d.D.gj 1≠0)
  (a:2≤(d.D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))
  (b:1≤(d.D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i)):i∈shallowOnes f:=by
 let x:=BinaryIRSProfile.domain i
 obtain ⟨v₂,w₂⟩:=uATA _ _ d.D.ucc a
 have v₁:=(rootMultiplicity_pos bn).mp b
 have l:=(d.D.unm i).2 0 0 (by rw[two];decide)
 exact uir.mpr ⟨by rw[←d.orders,two],
  (d.slopeFibre i).mp (uBNu d.D x (d.D.y i) v₂ v₁ l),
  (d.oddStable i 5 (Or.inr rfl)).mp ((odd44 d.D x).2.trans w₂)⟩
noncomputable def udc {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i=> f.k i=2∧exceptional f i ∧
  ((evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 3=0 ∨
   (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0)
theorem ukj {i:I}:
  i∈udc f↔f.k i=2∧exceptional f i ∧
  ((evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 3=0 ∨
   (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0):=by
 simp only[udc,Finset.mem_filter,Finset.mem_univ,true_and]
theorem uAzx (d:NativeAt f z P Az) (i:I) (two:d.D.k i=2)
  (bn:d.D.gj 1≠0)
  (a:1≤(d.D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))
  (b:2≤(d.D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i)):i∈udc f:=by
 let x:=BinaryIRSProfile.domain i
 have v₂:=(rootMultiplicity_pos d.D.ucc).mp a
 obtain ⟨v₁,w₁⟩:=uATA _ _ bn b
 have l:=(d.D.unm i).2 0 0 (by rw[two];decide)
 exact ukj.mpr ⟨by rw[←d.orders,two],
  (d.slopeFibre i).mp (uBNu d.D x (d.D.y i) v₂ v₁ l),
  Or.inl ((d.oddStable i 3 (Or.inl rfl)).mp ((odd44 d.D x).1.trans w₁))⟩
theorem uAzv (d:NativeAt f z P Az) (i:I) (two:f.k i=2) (ex:exceptional f i)
 (a:2≤(d.D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)):i∈udc f:=by
 obtain ⟨_,w₂⟩:=uATA _ _ d.D.ucc a
 exact ukj.mpr ⟨two,ex,
  Or.inr ((d.oddStable i 5 (Or.inr rfl)).mp ((odd44 d.D _).2.trans w₂))⟩
noncomputable def umK {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 udc f ∪ shallowOnes f
noncomputable def utI {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 (shallowOnes f).filter fun i=> (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 4=0 ∧
    (evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 3=0
theorem hit54 (d:NativeAt f z P Az) (i:I) (two:d.D.k i=1)
  (bn:d.D.gj 1≠0)
  (a:2≤(d.D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))
  (b:2≤(d.D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i))
  (c:(d.D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 4=0):i∈utI f:=by
 let x:=BinaryIRSProfile.domain i
 obtain ⟨_,w₁⟩:=uATA _ _ bn b
 exact Finset.mem_filter.mpr ⟨uAzw d i two bn a (by omega),(d.oddStable4 i).mp c,
   (d.oddStable i 3 (Or.inl rfl)).mp ((odd44 d.D x).1.trans w₁)⟩
theorem uASc (f:Model u₀ u₁ q):
  ∃ S ⊆ umK f,S.card=min 45000 (umK f).card ∧
   min 45000 (utI f).card≤(S ∩ utI f).card:=by
 have h:utI f⊆umK f:=by
  intro i hi
  exact Finset.mem_union_right _ (Finset.mem_filter.mp hi).1
 obtain ⟨T,sub,eq⟩:=Finset.le_card_iff_exists_subset_card.mp (min_le_right 45000 (utI f).card)
 obtain ⟨S,ss,su,size⟩:=Finset.exists_subsuperset_card_eq (sub.trans h)
   (show T.card≤min 45000 (umK f).card by rw[eq];exact min_le_min le_rfl (Finset.card_le_card h))
   (min_le_right _ _)
 exact ⟨S,su,size,eq.ge.trans (Finset.card_le_card (Finset.subset_inter ss sub))⟩
noncomputable def uhD {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 (uASc f).choose
theorem u2y:uhD f ⊆ umK f:=(uASc f).choose_spec.1
theorem u2x:(uhD f).card=min 45000 (umK f).card:=
 (uASc f).choose_spec.2.1
noncomputable def uh6 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 uhD f ∩ utI f
theorem uDit:min 45000 (utI f).card≤(uh6 f).card:=
 (uASc f).choose_spec.2.2
noncomputable def uno {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 uhD f ∩ shallowOnes f
noncomputable def uiB {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 uhD f ∩ udc f
noncomputable def ukc {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 uno f \ uh6 f
theorem uDiv:uh6 f ⊆ uno f:=by
 intro i hi
 obtain ⟨x,y⟩:=Finset.mem_inter.mp hi
 exact Finset.mem_inter.mpr ⟨x,(Finset.mem_filter.mp y).1⟩
theorem uAX7:(uno f).card=(ukc f).card+(uh6 f).card:=
 (Finset.card_sdiff_add_card_eq_card uDiv).symm
theorem ur5:
  uhD f=uiB f ∪ uno f:=by
 rw[uiB,uno,←Finset.inter_union_distrib_left]
 exact (Finset.inter_eq_left.mpr u2y).symm
theorem uASu:
  (uhD f).card=(uiB f).card+(uno f).card:=by
 rw[ur5]
 apply Finset.card_union_of_disjoint
 refine Finset.disjoint_left.mpr ?_
 intro i hi hj
 have two:=(ukj.mp (Finset.mem_inter.mp hi).2).1
 have one:=(uir.mp (Finset.mem_inter.mp hj).2).1
 omega
end
end ProximityPrize.SubmissionBinaryLower.ucb
namespace ProximityPrize.SubmissionBinaryLower.uda
open Polynomial ubi ubw ucZ
open ucK ucz ujb
open udC ueF ufW ucV
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubx (linePow)
open scoped Classical BigOperators
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
open ucb
theorem uABz {u₀ u₁:I→ K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤ H) (i:I) (hsh:i∈shallowOnes f):
  ∃ L:Fibre K,L≠0∧Bounds L 0 (3) H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
    (X:Fibre K)^(2*f.k i-1)*L:=by
 obtain ⟨one,bad,top⟩:=uir.mp hsh
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have h0:ordinateHom x y (f.F.coeff 1)=0:=by
  change taylor y (evalXAt (f.F.coeff 1) x)=0
  rw[show evalXAt (f.F.coeff 1) x=0 from bad,map_zero]
 have ep:p=g.map C:=by
  unfold p g
  rw[u2N,←f.eq,u2M x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
 obtain ⟨L,deg,lc,form⟩:=ueK.tail_data f i bad
 have hn:L≠0:=leadingCoeff_ne_zero.mp (lc ▸ ueK.leading_ne f i bad)
 have max_deg:L.natDegree≤3:=by
  have d:=natDegree_mul (pow_ne_zero (2*f.k i-1) Polynomial.X_ne_zero) hn
  rw[←form,natDegree_X_pow] at d
  change (taylor y (evalXAt (f.F.coeff 0) x)).natDegree=_ at d
  rw[natDegree_taylor] at d
  have q5:(evalXAt (f.F.coeff 0) x).natDegree≤5:=
   natDegree_map_le.trans (f.degree 0)
  have q4:(evalXAt (f.F.coeff 0) x).natDegree≠5:=by
   intro eq
   have lead:(evalXAt (f.F.coeff 0) x).coeff _=(evalXAt (f.F.coeff 0) x).leadingCoeff:=Polynomial.coeff_natDegree
   rw[eq] at lead
   have zx:=leadingCoeff_eq_zero.mp (lead.symm.trans top)
   rw[zx,natDegree_zero] at eq
   omega
  omega
 have hs (b:ℕ):(L.coeff b).natDegree≤ H:=
  ueK.u1F f i height bad L form b
 refine ⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
 ·have support (a b j:ℕ) (nz:c3 (L.map C:Fibre K) a b j≠0):
    a=0∧b≤3∧j≤ H:=by
   have az:a=0:=by
    by_contra n
    apply nz
    simp[c3,coeff_map,coeff_C,n]
   have e:(L.coeff b).coeff j≠0:=by
    simpa only [c3,coeff_map,coeff_C_zero,az] using nz
   have Cn:L.coeff b≠0:=fun z=> e (by rw[z,coeff_zero])
   exact ⟨az,(le_natDegree_of_ne_zero Cn).trans max_deg,(le_natDegree_of_ne_zero e).trans (hs b)⟩
  refine ⟨?_,?_,?_⟩
  ·intro a b j nz
   simp[(support a b j nz).1]
  ·intro a b j nz
   simpa using (support a b j nz).2.1
  ·intro a b j nz
   simpa using (support a b j nz).2.2
 ·change p=_
  rw[ep,show g=X^(2*f.k i-1)*L from form,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
theorem uACU {u₀ u₁:I→ K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤ H) (i:I) (hsh:i∈utI f):
  ∃ L:Fibre K,L≠0∧Bounds L 0 (1) H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
    (X:Fibre K)^(2*f.k i-1)*L:=by
 obtain ⟨sh,top4,top3⟩:=Finset.mem_filter.mp hsh
 obtain ⟨one,bad,top⟩:=uir.mp sh
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have h0:ordinateHom x y (f.F.coeff 1)=0:=by
  change taylor y (evalXAt (f.F.coeff 1) x)=0
  rw[show evalXAt (f.F.coeff 1) x=0 from bad,map_zero]
 have ep:p=g.map C:=by
  unfold p g
  rw[u2N,←f.eq,u2M x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
 obtain ⟨L,deg,lc,form⟩:=ueK.tail_data f i bad
 have hn:L≠0:=leadingCoeff_ne_zero.mp (lc ▸ ueK.leading_ne f i bad)
 have max_deg:L.natDegree≤1:=by
  have d:=natDegree_mul (pow_ne_zero (2*f.k i-1) Polynomial.X_ne_zero) hn
  rw[←form,natDegree_X_pow] at d
  change (taylor y (evalXAt (f.F.coeff 0) x)).natDegree=_ at d
  rw[natDegree_taylor] at d
  have q5:(evalXAt (f.F.coeff 0) x).natDegree≤5:=
   natDegree_map_le.trans (f.degree 0)
  have q4:(evalXAt (f.F.coeff 0) x).natDegree≠5:=by
   intro eq
   have lead:(evalXAt (f.F.coeff 0) x).coeff _=(evalXAt (f.F.coeff 0) x).leadingCoeff:=Polynomial.coeff_natDegree
   rw[eq] at lead
   have zx:=leadingCoeff_eq_zero.mp (lead.symm.trans top)
   rw[zx,natDegree_zero] at eq
   omega
  have no (r:ℕ) (hr:0<r) (z:(evalXAt (f.F.coeff 0) x).coeff r=0):
    (evalXAt (f.F.coeff 0) x).natDegree≠r:=by
   intro eq
   rw[←eq,coeff_natDegree] at z
   rw[leadingCoeff_eq_zero.mp z,natDegree_zero] at eq
   omega
  have h4:=no 4 (by decide) top4
  have h3:=no 3 (by decide) top3
  rw[one] at d
  omega
 have hs (b:ℕ):(L.coeff b).natDegree≤ H:=
  ueK.u1F f i height bad L form b
 refine ⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
 ·have support (a b j:ℕ) (nz:c3 (L.map C:Fibre K) a b j≠0):
    a=0∧b≤1∧j≤ H:=by
   have az:a=0:=by
    by_contra n
    apply nz
    simp[c3,coeff_map,coeff_C,n]
   have e:(L.coeff b).coeff j≠0:=by
    simpa only [c3,coeff_map,coeff_C_zero,az] using nz
   have Cn:L.coeff b≠0:=fun z=> e (by rw[z,coeff_zero])
   exact ⟨az,(le_natDegree_of_ne_zero Cn).trans max_deg,(le_natDegree_of_ne_zero e).trans (hs b)⟩
  refine ⟨?_,?_,?_⟩
  ·intro a b j nz
   simp[(support a b j nz).1]
  ·intro a b j nz
   simpa using (support a b j nz).2.1
  ·intro a b j nz
   simpa using (support a b j nz).2.2
 ·change p=_
  rw[ep,show g=X^(2*f.k i-1)*L from form,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
private theorem uDh3 {R:Type*} [CommRing R] (p:R[X]) (x:R) (n k:ℕ)
  (d:p.natDegree< n):
  (taylor x p).coeff k=∑ j∈Finset.range n,p.coeff j*(x^(j-k)*(j.choose k:R)):=by
 nth_rw 1 [p.as_sum_range' n d]
 simp only[map_sum,Polynomial.finsetSum_coeff,taylor_monomial,coeff_C_mul,coeff_X_add_C_pow]
private theorem uBjv (p:K[X][X]) (x:K[X]) (de:p.natDegree≤5):
  (taylor x p).coeff 3=p.coeff 3:=by
 rw[uDh3 _ _ 6 _ (de.trans_lt (by decide))]
 have four:(4:K[X])=0:=by
  rw[show (4:K[X])=2*2 by ring,CharTwo.two_eq_zero,zero_mul]
 have ten:(10:K[X])=0:=by
  rw[show (10:K[X])=2*5 by ring,CharTwo.two_eq_zero,zero_mul]
 simp only[Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
  show Nat.choose 0 3=0 by decide,show Nat.choose 1 3=0 by decide,
  show Nat.choose 2 3=0 by decide,show Nat.choose 3 3=1 by decide,
  show Nat.choose 4 3=4 by decide,show Nat.choose 5 3=10 by decide,
  Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,four,ten,mul_zero,
  Nat.sub_self,pow_zero,mul_one,zero_add,add_zero]
theorem uCBC {u₀ u₁:I→ K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤ H) (i:I) (one:f.k i=2) (bad:ueK.exceptional f i)
  (top:(evalXAt (f.F.coeff 0) (BinaryIRSProfile.domain i)).coeff 5=0):
  ∃ L:Fibre K,L≠0∧Bounds L 0 (1) H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
    (X:Fibre K)^(2*f.k i-1)*L:=by
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have h0:ordinateHom x y (f.F.coeff 1)=0:=by
  change taylor y (evalXAt (f.F.coeff 1) x)=0
  rw[show evalXAt (f.F.coeff 1) x=0 from bad,map_zero]
 have ep:p=g.map C:=by
  unfold p g
  rw[u2N,←f.eq,u2M x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
 obtain ⟨L,deg,lc,form⟩:=ueK.tail_data f i bad
 have hn:L≠0:=leadingCoeff_ne_zero.mp (lc ▸ ueK.leading_ne f i bad)
 have max_deg:L.natDegree≤1:=by
  have d:=natDegree_mul (pow_ne_zero (2*f.k i-1) Polynomial.X_ne_zero) hn
  rw[←form,natDegree_X_pow] at d
  change (taylor y (evalXAt (f.F.coeff 0) x)).natDegree=_ at d
  rw[natDegree_taylor] at d
  have q5:(evalXAt (f.F.coeff 0) x).natDegree≤5:=
   natDegree_map_le.trans (f.degree 0)
  have q4:(evalXAt (f.F.coeff 0) x).natDegree≠5:=by
   intro eq
   have lead:(evalXAt (f.F.coeff 0) x).coeff _=(evalXAt (f.F.coeff 0) x).leadingCoeff:=Polynomial.coeff_natDegree
   rw[eq] at lead
   have zx:=leadingCoeff_eq_zero.mp (lead.symm.trans top)
   rw[zx,natDegree_zero] at eq
   omega
  rw[one] at d
  omega
 have hs (b:ℕ):(L.coeff b).natDegree≤ H:=
  ueK.u1F f i height bad L form b
 refine ⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
 ·have support (a b j:ℕ) (nz:c3 (L.map C:Fibre K) a b j≠0):
    a=0∧b≤1∧j≤ H:=by
   have az:a=0:=by
    by_contra n
    apply nz
    simp[c3,coeff_map,coeff_C,n]
   have e:(L.coeff b).coeff j≠0:=by
    simpa only [c3,coeff_map,coeff_C_zero,az] using nz
   have Cn:L.coeff b≠0:=fun z=> e (by rw[z,coeff_zero])
   exact ⟨az,(le_natDegree_of_ne_zero Cn).trans max_deg,(le_natDegree_of_ne_zero e).trans (hs b)⟩
  refine ⟨?_,?_,?_⟩
  ·intro a b j nz
   simp[(support a b j nz).1]
  ·intro a b j nz
   simpa using (support a b j nz).2.1
  ·intro a b j nz
   simpa using (support a b j nz).2.2
 ·change p=_
  rw[ep,show g=X^(2*f.k i-1)*L from form,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
theorem uxN {u₀ u₁:I→ K} {q H:ℕ} (f:Model u₀ u₁ q)
  (height:mixed q f.F≤ H) (i:I) (hi:i∈udc f):
  ∃ r:ℕ,r≤5∧∃ L:Fibre K,L≠0∧Bounds L 0 1 H ∧
   (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=
    (X:Fibre K)^r*L:=by
 obtain ⟨two,bad,alt⟩:=ukj.mp hi
 rcases alt.symm with top|hc
 ·obtain ⟨L,n,b,h⟩:=uCBC f height i two bad top
  rw[two] at h
  exact ⟨3,by decide,L,n,b,h⟩
 refine ⟨4,by decide,?_⟩
 let x:=BinaryIRSProfile.domain i
 let y:=linePow u₀ u₁ q i
 let g:=ordinateHom x y (f.F.coeff 0)
 let p:=(localized x y f.fc).coeff 0
 have h0:ordinateHom x y (f.F.coeff 1)=0:=by
  change taylor y (evalXAt (f.F.coeff 1) x)=0
  rw[show evalXAt (f.F.coeff 1) x=0 from bad,map_zero]
 have ep:p=g.map C:=by
  unfold p g
  rw[u2N,←f.eq,u2M x y f.F f.slope.le,h0,Polynomial.map_zero,zero_mul,add_zero]
 obtain ⟨L₀,deg₀,lc,form₀⟩:=ueK.tail_data f i bad
 rw[two] at deg₀ form₀
 change g=X^3*L₀ at form₀
 have h0c:L₀.coeff 0=0:=by
  have h:g.coeff 3=0:=(uBjv _ y (natDegree_map_le.trans (f.degree 0))).trans hc
  rw[form₀,show (3:ℕ)=0+3 by decide] at h
  simpa only [coeff_X_pow_mul] using h
 let L:=L₀.divX
 have hdiv:L₀=X*L:=by
  simpa only [L,h0c,Polynomial.C_0,add_zero] using (Polynomial.X_mul_divX_add L₀).symm
 have deg:L.natDegree≤1:=by
  rw[show L=L₀.divX from rfl,natDegree_divX_eq_natDegree_tsub_one]
  omega
 have form:g=X^4*L:=by
  rw[form₀,hdiv,←mul_assoc,←pow_succ]
 have hn₀:L₀≠0:=leadingCoeff_ne_zero.mp (lc ▸ ueK.leading_ne f i bad)
 have hn:L≠0:=fun h=> hn₀ (by rw[hdiv,h,mul_zero])
 have hs (b:ℕ):(L.coeff b).natDegree≤ H:=
  by
   rw[show L=L₀.divX from rfl,coeff_divX]
   apply ueK.u1F f i height bad L₀
   rw[two]
   exact form₀
 refine ⟨L.map C,(Polynomial.map_ne_zero_iff C_injective).mpr hn,?_,?_⟩
 ·have support (a b j:ℕ) (nz:c3 (L.map C:Fibre K) a b j≠0):
    a=0∧b≤1∧j≤ H:=by
   have az:a=0:=by
    by_contra n
    apply nz
    simp[c3,coeff_map,coeff_C,n]
   have e:(L.coeff b).coeff j≠0:=by
    simpa only [c3,coeff_map,coeff_C_zero,az] using nz
   have Cn:L.coeff b≠0:=fun z=> e (by rw[z,coeff_zero])
   exact ⟨az,(le_natDegree_of_ne_zero Cn).trans deg,(le_natDegree_of_ne_zero e).trans (hs b)⟩
  refine ⟨?_,?_,?_⟩
  ·intro a b j nz
   simp[(support a b j nz).1]
  ·intro a b j nz
   simpa using (support a b j nz).2.1
  ·intro a b j nz
   simpa using (support a b j nz).2.2
 ·change p=_
  rw[ep,form,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
end ProximityPrize.SubmissionBinaryLower.uda
end
end UnitGroupOfShallow45

section UnitBetaDirectBase6436
namespace ProximityPrize.SubmissionBinaryLower.ufn
open ubl (wY N)
open udo (CapWitness)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted
abbrev A6430:ℕ:=1476660
end ProximityPrize.SubmissionBinaryLower.ufn
namespace ProximityPrize.SubmissionBinaryLower.ufn.uADf
open ubl (wY N)
open udo (CapWitness)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucb ubx ucV ucT.Weighted
open ucZ
open uld (finiteOnes uAAl)
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ubi ubw ucq ucZ
open ucz uck uf8 ucK
open udC ueF
open ucb ucF uby
open uda
open udj (regular three)
open ueK (exceptional)
open ubx (linePow)
open udD (G_val)
open ucg (count)
open ucu (exceptionalCount)
open udH (udb)
open ueS ucV
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation (priority := high) "X" => Polynomial.X
theorem upI {u₀ u₁:I→K} {q:ℕ} {f:Model u₀ u₁ q}
  {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az):
  three f ⊆ Az:=by
 intro i hi
 rw[← d.fitSet]
 exact d.forcedFits i (d.orders ▸ (Finset.mem_filter.mp hi).2)
end ProximityPrize.SubmissionBinaryLower.ufn.uADf
end UnitBetaDirectBase6436

namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
-- BPROWS77 {
def bpRzero1 : Rate:=⟨7440737,5727531,393693,1689698,107903,38338,426875⟩
theorem bpLzero1k0 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:bpHzero0 H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ) :
 0 ≤ 497944*H+3502056*a+107903*i+426875*m-1689698*x0+745280*xC+338678*y+8755140*ρ-4199996*τ+400002*φ+7440737:=by
 obtain ⟨⟨f4,f4_1⟩,f5,⟨f6,_⟩,f7,f9,f10,_,⟨f12,f12_1⟩,f13,f14,f15,f16,⟨f19,f19_1⟩,f20,f22,f23,⟨f25,f25_1⟩,f27,f28,f37,f40,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -497944*H-3502056*a-107903*i-426875*m+1689698*x0-745280*xC-338678*y-8755140*ρ+4199996*τ-400002*φ-7440738 := by clear * - bad0;omega
 obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
 ·obtain h1|h1:=lt_or_ge x2 0
  ·obtain h2|h2:=lt_or_ge x3 0
   ·linarith only[f12_1,f14,f19,f20,f25_1,h1,h2]
   ·obtain f22|f22:=f22
    ·linarith only[f20,f22]
    ·linarith only[bad,f10,f13,f14,f15,f20,f20_1,f22,f27,f4_1,f9,h2]
  ·linarith only[bad,f10,f12,f13,f15,f19,f20,f28,f5,f7,f9,h1]
 ·obtain f23|f23|f23:=f23
  ·linarith only[f20,f23]
  ·linarith only[bad,f10,f13,f15,f16,f20_1,f23,f28,f4_1,f5,f9]
  ·obtain f37|f37|f37|f37|f37|f37|f37|f37:=f37
   ·linarith only[f20,f37]
   ·linarith only[f13,f20_1,f37,f6,f7]
   ·linarith only[f14,f20,f37,f7]
   ·linarith only[f14,f20,f20_1,f37,f7]
   ·linarith only[f13,f19_1,f20,f37,f6,f7]
   ·linarith only[f13,f14,f20,f20_1,f37,f6,f7]
   ·linarith only[bad,f10,f14,f15,f19_1,f20,f23,f28,f37,f4_1,f9]
   ·obtain f40|f40|f40|f40|f40|f40|f40|f40|f40:=f40
    ·linarith only[f20,f40]
    ·linarith only[f13,f20_1,f40,f6,f7]
    ·linarith only[f14,f20,f40,f7]
    ·linarith only[f14,f20,f20_1,f40,f7]
    ·linarith only[f13,f19_1,f20,f40,f6,f7]
    ·linarith only[f13,f14,f20,f20_1,f40,f6,f7]
    ·linarith only[bad,f10,f14,f15,f19_1,f20,f23,f27,f37,f40,f4_1,f9]
    ·obtain h3|h3:=lt_or_ge ρ 0
     ·linarith only[bad,f10,f14,f15,f20_1,f23,f27,f37,f40,f4_1,f9,h3]
     ·linarith only[bad,f10,f14,f16,f19_1,f23,f40,f4_1,f5,f9,h3]
    ·obtain h4|h4:=lt_or_ge φ 1
     ·obtain h5|h5:=lt_or_ge x3 0
      ·linarith only[bad,f10,f15,f20_1,f23,f37,f4,f40,f5,f6,f9,h4,h5]
      ·linarith only[bad,f10,f15,f19_1,f20,f23,f27,f40,f4_1,f6,f9,h4,h5]
     ·obtain h6|h6:=lt_or_ge ρ 0
      ·linarith only[bad,f10,f14,f15,f20_1,f23,f40,f4_1,f6,f9,h4,h6]
      ·obtain h7|h7:=lt_or_ge x3 (-1)
       ·linarith only[bad,f10,f14,f16,f20_1,f23,f37,f40,f4_1,f5,f6,f9,h7]
       ·linarith only[bad,f10,f13,f15,f19_1,f25,f4_1,f5,f9,h4,h6,h7]
theorem bpSzero1k0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0  ≤  437757*((8*a+20*ρ-8*τ))+497944*(H)+338678*(y)-697940*(τ)+745280*(ucQ76 2 τ)+400002*(φ)+107903*(i)+426875*(m)-1689698*((a%2))+7440737:=by
 have hL:=bpLzero1k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFzero0 s dv info lev)
 linarith only[hL]
theorem bpLzero1k1 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ:ℤ) (hh:bpHzero1 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 x8 xC y ρ τ φ) :
 0 ≤ 497944*H+3502056*a+107903*i+426875*m-1689698*x0+745280*xC+338678*y+8755140*ρ-4199996*τ+400002*φ+5727531:=by
 obtain ⟨_,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,_,f9,f10,_,_,f13,f14,f15,f16,_,⟨f19,f19_1⟩,f20,_,f23,_,f26,_,_,_,f33,f34,⟨f35,_⟩,_,f43,f44,_,f46,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -497944*H-3502056*a-107903*i-426875*m+1689698*x0-745280*xC-338678*y-8755140*ρ+4199996*τ-400002*φ-5727532 := by clear * - bad0;omega
 obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
 ·obtain f26|⟨f26,f26_1⟩:=f26
  ·linarith only[bad,f10,f13,f15,f19,f20,f26,f34,f4_1,f9]
  ·linarith only[f20,f26_1]
 ·obtain f26|⟨f26,f26_1⟩:=f26
  ·obtain f23|f23|f23:=f23
   ·linarith only[f20,f23]
   ·linarith only[bad,f10,f13,f15,f16,f20_1,f23,f34,f4_1,f5,f9]
   ·obtain f43|f43|f43|f43|f43|f43|f43|f43:=f43
    ·linarith only[f20,f43]
    ·linarith only[f13,f20_1,f43,f6,f7]
    ·linarith only[f20,f26,f43,f7]
    ·linarith only[f20,f20_1,f26,f43,f7]
    ·linarith only[f13,f19_1,f20,f43,f6,f7]
    ·linarith only[f13,f20,f20_1,f26,f43,f6,f7]
    ·linarith only[bad,f10,f15,f19_1,f20,f23,f26,f34,f43,f4_1,f9]
    ·obtain f44|f44|f44|f44|f44|f44|f44|f44:=f44
     ·linarith only[f20,f44]
     ·linarith only[f13,f20_1,f44,f6,f7]
     ·linarith only[f20,f26,f44,f7]
     ·linarith only[f20,f20_1,f26,f44,f7]
     ·linarith only[f13,f19_1,f20,f44,f6,f7]
     ·linarith only[f13,f20,f20_1,f26,f44,f6,f7]
     ·linarith only[bad,f10,f15,f16,f19_1,f23,f26,f33,f43,f44,f4_1,f6_1,f9]
     ·obtain f46|f46|f46|f46|f46|f46|f46|f46|f46:=f46
      ·linarith only[f20,f46]
      ·linarith only[f13,f20_1,f46,f6,f7]
      ·linarith only[f20,f26,f46,f7]
      ·linarith only[f20,f20_1,f26,f46,f7]
      ·linarith only[f13,f19_1,f20,f46,f6,f7]
      ·linarith only[f13,f20,f20_1,f26,f46,f6,f7]
      ·linarith only[bad,f10,f15,f19_1,f20,f23,f26,f33,f43,f46,f4_1,f9]
      ·linarith only[bad,f10,f15,f16,f19_1,f23,f26,f46,f4_1,f5,f9]
      ·obtain h1|h1:=lt_or_ge x6 0
       ·linarith only[bad,f10,f16,f20_1,f23,f26,f44,f46,f4_1,f5,f6,f9,h1]
       ·linarith only[bad,f10,f15,f19_1,f23,f26,f33,f35,f43,f46,f4_1,f6_1,f9,h1]
  ·linarith only[bad,f10,f14,f15,f16,f20_1,f26,f34,f4_1,f5,f9]
theorem bpSzero1k1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0  ≤  437757*((8*a+20*ρ-8*τ))+497944*(H)+338678*(y)-697940*(τ)+745280*(ucQ76 2 τ)+400002*(φ)+107903*(i)+426875*(m)-1689698*((a%2))+5727531:=by
 have hL:=bpLzero1k1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFzero1 s dv info lev)
 linarith only[hL]
theorem bpLzero1k2 (H a i m t x0 x1 x2 x3 x4 xA xC y ρ τ φ:ℤ) (hh:bpHzero2 H a i m t x0 x1 x2 x3 x4 xA xC y ρ τ φ) :
 0 ≤ 497944*H+3502056*a+107903*i+426875*m-1689698*x0-38338*xA+745280*xC+338678*y+8755140*ρ-4199996*τ+400002*φ:=by
 obtain ⟨⟨_,f3_1⟩,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,f13,f14,f15,f16,⟨f19,f19_1⟩,f20,f21,f22,f26,f27,⟨f35,f35_1⟩,f37,f38,f47,f49,f50,_,⟨f111,_⟩,_,f104,_,_,_,_,_,_,⟨g2,g2_1⟩,_,_,_⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -497944*H-3502056*a-107903*i-426875*m+1689698*x0+38338*xA-745280*xC-338678*y-8755140*ρ+4199996*τ-400002*φ-1 := by clear * - bad0;omega
 obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
 ·obtain f22|f22:=f22
  ·linarith only[f20,f22]
  ·obtain h1|h1:=lt_or_ge t 1
   ·obtain ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
    ·obtain h2|h2:=lt_or_ge x3 0
     ·linarith only[f14,f19,f20,f35_1,f7,h2]
     ·linarith only[bad,f10,f13,f15,f20,f20_1,f22,f26,f26_1,f37,f5,f9,h2]
    ·linarith only[f13,f19,f26,f6,h1]
   ·obtain h3|h3:=lt_or_ge x1 1
    ·obtain h4|h4:=lt_or_ge ρ 0
     ·linarith only[f22,f8,g2_1,h3,h4]
     ·linarith only[bad,f10,f15,f20,f20_1,f27,f38,f5,f6_1,f7,f9,h1,h4]
    ·obtain h5|h5:=lt_or_ge t 2
     ·linarith only[bad,f10,f111,f13,f15,f19,f20,f22,f27,f38,f3_1,f9,h3,h5]
     ·obtain h6|h6:=lt_or_ge x1 2
      ·obtain h7|h7:=lt_or_ge x3 1
       ·linarith only[f19,f20,f22,f35_1,g2,h3,h7]
       ·linarith only[bad,f10,f15,f20_1,f27,f35,f37,f3_1,f6_1,f8,f9,g2_1,h5,h6,h7]
      ·linarith only[bad,f10,f13,f15,f19,f20,f22,f27,f38,f3_1,f4_1,f9,h6]
 ·obtain f21|f21|f21|f21:=f21
  ·linarith only[f20,f21]
  ·obtain f47|f47|f47|f47|f47|f47|f47|f47:=f47
   ·linarith only[f20,f47]
   ·linarith only[f13,f20_1,f47,f6,f7]
   ·linarith only[f14,f20,f47,f7]
   ·linarith only[f14,f20,f20_1,f47,f7]
   ·linarith only[f13,f19_1,f20,f47,f6,f7]
   ·linarith only[f13,f20,f20_1,f21,f47,f6,f7]
   ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
    ·linarith only[f20,f49]
    ·linarith only[f13,f20_1,f49,f6,f7]
    ·linarith only[f14,f20,f49,f7]
    ·linarith only[f14,f20,f47,f49,f7]
    ·linarith only[f13,f19_1,f20,f49,f6,f7]
    ·linarith only[f13,f20,f20_1,f21,f49,f6,f7]
    ·obtain h8|h8:=lt_or_ge x2 1
     ·linarith only[f11_1,f20,h8]
     ·obtain h9|h9:=lt_or_ge x3 0
      ·linarith only[f35_1,f47,h9]
      ·obtain h10|h10:=lt_or_ge x1 2
       ·linarith only[bad,f10,f11,f16,f19_1,f21,f27,f47,f49,f4_1,f9,g2_1,h10,h8]
       ·obtain h11|h11:=lt_or_ge ρ (-1)
        ·linarith only[bad,f10,f11,f14,f16,f20_1,f21,f27,f38,f4_1,f9,h11,h8]
        ·linarith only[bad,f10,f14,f16,f19_1,f21,f27,f35,f3_1,f49,f9,h10,h11,h9]
    ·obtain h12|h12:=lt_or_ge x2 1
     ·linarith only[f11_1,f20,h12]
     ·linarith only[bad,f10,f11,f14,f16,f19_1,f21,f27,f47,f49,f4_1,f9,h12]
    ·obtain h13|h13:=lt_or_ge x2 1
     ·linarith only[f11_1,f20,h13]
     ·linarith only[bad,f10,f11,f14,f16,f19_1,f21,f27,f47,f49,f4_1,f9,h13]
    ·obtain h14|h14:=lt_or_ge x2 1
     ·linarith only[f11_1,f20,h14]
     ·linarith only[bad,f10,f11,f14,f16,f19_1,f21,f27,f47,f49,f4_1,f6,f9,h14]
    ·obtain h15|h15:=lt_or_ge x2 1
     ·linarith only[f11_1,f20,h15]
     ·linarith only[bad,f10,f11,f14,f16,f19_1,f21,f27,f47,f49,f4_1,f6,f9,h15]
    ·obtain h16|h16:=lt_or_ge x2 1
     ·linarith only[f11_1,f20,h16]
     ·linarith only[bad,f10,f11,f14,f16,f19_1,f21,f27,f47,f49,f4_1,f6,f9,h16]
    ·obtain h17|h17:=lt_or_ge x2 1
     ·linarith only[f11_1,f20,h17]
     ·linarith only[bad,f10,f11,f14,f16,f19_1,f21,f27,f47,f49,f4_1,f6,f9,h17]
   ·obtain f50|f50|f50|f50|f50|f50|f50|f50|f50:=f50
    ·linarith only[f20,f50]
    ·linarith only[f13,f20_1,f50,f6,f7]
    ·linarith only[f14,f20,f50,f7]
    ·linarith only[f14,f20,f20_1,f50,f7]
    ·linarith only[f13,f19_1,f20,f50,f6,f7]
    ·linarith only[f13,f20,f20_1,f21,f50,f6,f7]
    ·obtain h18|h18:=lt_or_ge x2 1
     ·linarith only[f11_1,f20,h18]
     ·obtain h19|h19:=lt_or_ge x1 2
      ·linarith only[bad,f10,f11,f16,f19_1,f21,f27,f37,f47,f4_1,f50,f9,g2_1,h18,h19]
      ·linarith only[bad,f10,f11,f14,f16,f20_1,f21,f27,f37,f3_1,f47,f4_1,f9,h18,h19]
    ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
     ·linarith only[f20,f49]
     ·linarith only[f13,f20_1,f49,f6,f7]
     ·linarith only[f14,f20,f49,f7]
     ·linarith only[f14,f20,f20_1,f49,f7]
     ·linarith only[f13,f19_1,f20,f49,f6,f7]
     ·linarith only[f13,f20,f20_1,f21,f49,f6,f7]
     ·obtain h20|h20:=lt_or_ge ρ 1
      ·obtain h21|h21:=lt_or_ge x2 1
       ·linarith only[f11_1,f20,h21]
       ·obtain h22|h22:=lt_or_ge x1 1
        ·linarith only[f11,f14,g2_1,h20,h21,h22]
        ·obtain h23|h23:=lt_or_ge ρ 0
         ·obtain h24|h24:=lt_or_ge H 6
          ·linarith only[bad,f10,f11,f16,f20_1,f21,f27,f37,f47,f4_1,f9,h21,h23,h24]
          ·linarith only[bad,f10,f11,f14,f16,f20_1,f27,f37,f47,f4_1,f9,h21,h24]
         ·linarith only[bad,f10,f14,f16,f19_1,f21,f27,f3_1,f49,f4_1,f9,h22,h23]
      ·obtain f104|f104|f104:=f104
       ·linarith only[bad,f10,f104,f14,f16,f19_1,f21,f27,f49,f5,f9,h20]
       ·linarith only[bad,f10,f104,f14,f16,f19_1,f21,f27,f49,f4_1,f5,f9]
       ·linarith only[bad,f10,f104,f14,f19_1,f21,f27,f49,f4_1,f5,f9,h20]
     ·obtain h25|h25:=lt_or_ge ρ 1
      ·obtain h26|h26:=lt_or_ge x2 1
       ·linarith only[f11_1,f20,h26]
       ·obtain h27|h27:=lt_or_ge x1 1
        ·linarith only[f11,f14,g2_1,h25,h26,h27]
        ·obtain h28|h28:=lt_or_ge ρ 0
         ·linarith only[bad,f10,f11,f14,f16,f19_1,f21,f27,f49,f4_1,f9,h26,h28]
         ·linarith only[bad,f10,f14,f16,f19_1,f21,f27,f3_1,f49,f4_1,f9,h27,h28]
      ·obtain f104|f104|f104:=f104
       ·linarith only[bad,f10,f104,f14,f16,f19_1,f21,f27,f49,f5,f9,h25]
       ·linarith only[bad,f10,f104,f14,f16,f19_1,f21,f27,f49,f4_1,f5,f9]
       ·linarith only[bad,f10,f104,f14,f19_1,f21,f27,f49,f4_1,f5,f9,h25]
     ·obtain h29|h29:=lt_or_ge x2 1
      ·linarith only[f11_1,f20,h29]
      ·obtain h30|h30:=lt_or_ge ρ 1
       ·obtain h31|h31:=lt_or_ge x1 1
        ·linarith only[f11,f14,g2_1,h29,h30,h31]
        ·linarith only[bad,f10,f11,f14,f16,f20_1,f21,f27,f3_1,f49,f4_1,f9,h29,h31]
       ·linarith only[bad,f10,f14,f16,f20_1,f21,f27,f49,f4_1,f5,f9,h30]
     ·obtain h32|h32:=lt_or_ge x2 1
      ·linarith only[f11_1,f20,h32]
      ·linarith only[bad,f10,f11,f14,f16,f19_1,f21,f27,f49,f4_1,f5,f6,f9,h32]
     ·obtain h33|h33:=lt_or_ge x2 1
      ·linarith only[f11_1,f20,h33]
      ·obtain h34|h34:=lt_or_ge ρ 1
       ·linarith only[bad,f10,f11,f14,f16,f20_1,f21,f27,f49,f4_1,f6,f9,h33,h34]
       ·linarith only[bad,f10,f14,f16,f20_1,f21,f27,f49,f5,f6,f7,f9,h34]
     ·obtain h35|h35:=lt_or_ge ρ 1
      ·obtain h36|h36:=lt_or_ge x2 1
       ·linarith only[f11_1,f20,h36]
       ·obtain h37|h37:=lt_or_ge x1 1
        ·linarith only[f11,f14,g2_1,h35,h36,h37]
        ·obtain h38|h38:=lt_or_ge ρ 0
         ·linarith only[bad,f10,f11,f14,f16,f20_1,f21,f27,f49,f4_1,f6,f9,h36,h38]
         ·linarith only[bad,f10,f14,f16,f20_1,f21,f27,f3_1,f49,f4_1,f6,f9,h37,h38]
      ·obtain f104|f104|f104:=f104
       ·linarith only[bad,f10,f104,f14,f16,f20_1,f21,f27,f49,f5,f6,f9,h35]
       ·linarith only[bad,f10,f104,f14,f16,f20_1,f21,f27,f49,f4_1,f5,f6,f9]
       ·linarith only[bad,f10,f104,f14,f20_1,f21,f27,f49,f4_1,f5,f6,f9,h35]
     ·obtain h39|h39:=lt_or_ge ρ 1
      ·obtain h40|h40:=lt_or_ge x2 1
       ·linarith only[f11_1,f20,h40]
       ·obtain h41|h41:=lt_or_ge x1 1
        ·linarith only[f11,f14,g2_1,h39,h40,h41]
        ·obtain h42|h42:=lt_or_ge ρ 0
         ·linarith only[bad,f10,f11,f14,f16,f20_1,f21,f27,f49,f4_1,f6,f9,h40,h42]
         ·linarith only[bad,f10,f14,f16,f20_1,f21,f27,f3_1,f49,f4_1,f6,f9,h41,h42]
      ·obtain f104|f104|f104:=f104
       ·obtain ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
        ·linarith only[bad,f10,f14,f16,f19_1,f21,f26,f26_1,f5,f50,f9,h39]
        ·linarith only[bad,f10,f104,f16,f19_1,f21,f26,f27,f4_1,f50,f9,h39]
       ·linarith only[bad,f10,f104,f14,f16,f19_1,f21,f27,f4_1,f5,f50,f9]
       ·linarith only[bad,f10,f104,f14,f19_1,f21,f27,f4_1,f5,f50,f9,h39]
    ·obtain h43|h43:=lt_or_ge ρ 1
     ·obtain h44|h44:=lt_or_ge x2 1
      ·linarith only[f11_1,f20,h44]
      ·obtain h45|h45:=lt_or_ge x1 1
       ·linarith only[f11,f14,g2_1,h43,h44,h45]
       ·obtain h46|h46:=lt_or_ge ρ 0
        ·linarith only[bad,f10,f11,f14,f16,f20_1,f21,f27,f4_1,f50,f6,f9,h44,h46]
        ·linarith only[bad,f10,f14,f16,f20_1,f21,f27,f3_1,f4_1,f50,f6,f9,h45,h46]
     ·obtain f104|f104|f104:=f104
      ·obtain ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
       ·obtain h47|h47:=lt_or_ge x3 (-1)
        ·linarith only[f104,f14,f20_1,f47,f7,h47]
        ·linarith only[bad,f10,f13,f16,f19_1,f26_1,f35,f5,f50,f6,f7,f9,h43,h47]
       ·linarith only[bad,f10,f104,f16,f20_1,f21,f26,f27,f4_1,f50,f6,f9,h43]
      ·obtain h48|h48:=lt_or_ge x2 3
       ·linarith only[f104,f11_1,h48]
       ·linarith only[bad,f10,f11,f14,f16,f20_1,f21,f27,f4_1,f5,f50,f6,f9,h48]
      ·linarith only[bad,f10,f104,f14,f20_1,f21,f27,f4_1,f5,f50,f6,f9,h43]
  ·linarith only[bad,f10,f13,f15,f20,f20_1,f21,f27,f38,f4_1,f5,f9]
  ·linarith only[bad,f10,f13,f15,f20,f20_1,f21,f27,f38,f4_1,f5,f9]
theorem bpSzero1k2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0  ≤  437757*((8*a+20*ρ-8*τ))+497944*(H)+338678*(y)-697940*(τ)+745280*(ucQ76 2 τ)+400002*(φ)+107903*(i)+426875*(m)-1689698*((a%2))-38338*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have hL:=bpLzero1k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFzero2 s dv info lev)
 linarith only[hL]
theorem bpLzero1k3 (H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ:ℤ) (hh:bpHzero3 H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ) :
 0 ≤ 497944*H+3502056*a+107903*i+426875*m-1689698*x0+745280*xC+338678*y+8755140*ρ-4199996*τ+400002*φ-393693:=by
 obtain ⟨⟨_,f4_1⟩,_,f9,f10,_,f13,f14,f15,f16,⟨f19,_⟩,_,_,_,f27,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -497944*H-3502056*a-107903*i-426875*m+1689698*x0-745280*xC-338678*y-8755140*ρ+4199996*τ-400002*φ+393692 := by clear * - bad0;omega
 linarith only[bad,f10,f13,f14,f15,f16,f19,f27,f4_1,f9]
theorem bpSzero1k3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0  ≤  437757*((8*a+20*ρ-8*τ))+497944*(H)+338678*(y)-697940*(τ)+745280*(ucQ76 2 τ)+400002*(φ)+107903*(i)+426875*(m)-1689698*((a%2))-393693:=by
 have hL:=bpLzero1k3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFzero3 s dv info lev)
 linarith only[hL]
theorem bpLzero1k4 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:bpHzero4 H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ) :
 0 ≤ 497944*H+3502056*a+107903*i+426875*m-1689698*x0+745280*xC+338678*y+8755140*ρ-4199996*τ+400002*φ:=by
 obtain ⟨⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,⟨f19,f19_1⟩,f20,_,f30,f31,⟨f33,f33_1⟩,f35,f36,f45,f48,_,_,_,f104,f108,_,⟨gdv,_⟩,_,_,⟨_,g2_1⟩,_,_,_,_⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -497944*H-3502056*a-107903*i-426875*m+1689698*x0-745280*xC-338678*y-8755140*ρ+4199996*τ-400002*φ-1 := by clear * - bad0;omega
 obtain f31|f31|f31:=f31
 ·obtain f48|f48|f48|f48|f48|f48|f48|f48|f48:=f48
  ·obtain f30|f30|f30:=f30
   ·obtain h1|h1:=lt_or_ge ρ 0
    ·obtain h2|h2:=lt_or_ge x3 0
     ·obtain h3|h3:=lt_or_ge t 3
      ·linarith only[f19,f31,f6,f8,h1,h3]
      ·obtain h4|h4:=lt_or_ge x4 1
       ·linarith only[f19,f30,f33_1,f48,h1,h4]
       ·linarith only[bad,f10,f15,f19,f30,f31,f33,f35,f4_1,f8,f9,h4]
     ·linarith only[f12,h1,h2]
    ·obtain h5|h5:=lt_or_ge x4 0
     ·linarith only[f19,f30,f33_1,f48,f7,h5]
     ·linarith only[bad,f10,f13,f15,f30,f31,f35,f48,f5,f9,h1,h5]
   ·linarith only[f30,f48]
   ·obtain h6|h6:=lt_or_ge x4 0
    ·linarith only[f14,f19,f33_1,f48,f7,h6]
    ·linarith only[bad,f10,f13,f14,f15,f30,f31,f35,f48,f5,f9,h6]
  ·linarith only[f13,f19,f48,f6,f7]
  ·obtain f30|f30|f30:=f30
   ·obtain h7|h7:=lt_or_ge ρ 0
    ·linarith only[f30,f48,f8,h7]
    ·obtain h8|h8:=lt_or_ge x4 0
     ·linarith only[f19,f30,f33_1,f48,f7,h8]
     ·obtain h9|h9:=lt_or_ge x0 1
      ·linarith only[bad,f10,f13,f15,f19,f30,f31,f33,f35,f9,h8,h9]
      ·linarith only[bad,f10,f13,f15,f19,f36,f48,f5,f9,h7,h9]
   ·linarith only[f14,f30,f48,f7]
   ·obtain h10|h10:=lt_or_ge x4 0
    ·linarith only[f14,f19,f33_1,f48,f7,h10]
    ·linarith only[bad,f10,f14,f15,f19,f30,f31,f33,f35,f5,f9,h10]
  ·linarith only[f14,f19,f48,f7,f8]
  ·linarith only[f13,f19_1,f48,f6,f7,f8]
  ·linarith only[f13,f14,f19,f48,f6,f7,f8]
  ·obtain f30|f30|f30:=f30
   ·obtain h11|h11:=lt_or_ge x4 0
    ·linarith only[f33_1,f48,h11]
    ·obtain h12|h12:=lt_or_ge τ 1
     ·obtain h13|h13:=lt_or_ge ρ 0
      ·obtain h14|h14:=lt_or_ge x3 0
       ·obtain h15|h15:=lt_or_ge t 3
        ·linarith only[f19,f31,f6,f8,h13,h15]
        ·obtain h16|h16:=lt_or_ge x4 1
         ·linarith only[f19,f30,f33_1,h12,h13,h16]
         ·linarith only[bad,f10,f15,f19,f30,f31,f33,f35,f4_1,f8,f9,h16]
       ·linarith only[f12,h13,h14]
      ·linarith only[bad,f10,f13,f15,f30,f31,f35,f5,f9,h11,h12,h13]
     ·obtain h17|h17:=lt_or_ge x2 1
      ·linarith only[f11_1,h12,h17]
      ·obtain h18|h18:=lt_or_ge x3 0
       ·obtain h19|h19:=lt_or_ge a 6
        ·obtain f20|f20:=f20
         ·linarith only[f20,h12]
         ·linarith only[bad,f10,f11,f15,f20,f31,f33,f35,f4_1,f9,h11,h17,h19]
        ·linarith only[bad,f10,f11,f16,f19,f30,f31,f35,f4_1,f9,h11,h17,h19]
       ·linarith only[bad,f10,f11,f12,f16,f19_1,f31,f35,f48,f4_1,f9,h11,h17,h18]
   ·obtain h20|h20:=lt_or_ge x2 1
    ·linarith only[f11_1,f30,h20]
    ·obtain h21|h21:=lt_or_ge x4 0
     ·linarith only[f33_1,f48,h21]
     ·obtain h22|h22:=lt_or_ge x3 0
      ·obtain h23|h23:=lt_or_ge H 6
       ·obtain f20|f20:=f20
        ·linarith only[f20,f30]
        ·obtain h24|h24:=lt_or_ge a 6
         ·linarith only[bad,f10,f11,f15,f20,f31,f33,f35,f3_1,f9,g2_1,h20,h21,h24]
         ·linarith only[bad,f10,f11,f16,f19,f31,f35,f4_1,f9,h20,h21,h23,h24]
       ·obtain h25|h25:=lt_or_ge x1 3
        ·obtain f20|f20:=f20
         ·linarith only[f20,f30]
         ·linarith only[bad,f10,f11,f16,f20,f33,f35,f4_1,f9,g2_1,h20,h21,h23,h25]
        ·linarith only[bad,f10,f11,f14,f16,f19,f31,f35,f3_1,f4_1,f9,h20,h21,h25]
      ·linarith only[bad,f10,f11,f12,f16,f19_1,f31,f35,f48,f4_1,f9,h20,h21,h22]
   ·obtain h26|h26:=lt_or_ge x4 0
    ·linarith only[f33_1,f48,h26]
    ·linarith only[bad,f10,f13,f14,f15,f30,f31,f35,f48,f5,f9,h26]
  ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
   ·obtain f30|f30|f30:=f30
    ·obtain h27|h27:=lt_or_ge ρ 0
     ·obtain h28|h28:=lt_or_ge x3 0
      ·obtain h29|h29:=lt_or_ge t 3
       ·linarith only[f19,f31,f6,f8,h27,h29]
       ·obtain h30|h30:=lt_or_ge x4 1
        ·linarith only[f19,f30,f33_1,f45,h27,h30]
        ·linarith only[bad,f10,f15,f19,f30,f31,f33,f35,f4_1,f8,f9,h30]
      ·linarith only[f12,h27,h28]
     ·obtain h31|h31:=lt_or_ge x4 0
      ·linarith only[f19,f30,f33_1,f45,f7,h31]
      ·linarith only[bad,f10,f13,f15,f30,f31,f35,f45,f5,f9,h27,h31]
    ·linarith only[f30,f45]
    ·obtain h32|h32:=lt_or_ge x4 0
     ·linarith only[f14,f19,f33_1,f45,f7,h32]
     ·linarith only[bad,f10,f13,f14,f15,f30,f31,f35,f45,f5,f9,h32]
   ·linarith only[f13,f19,f45,f6,f7]
   ·obtain f30|f30|f30:=f30
    ·obtain h33|h33:=lt_or_ge ρ 0
     ·linarith only[f30,f45,f8,h33]
     ·obtain h34|h34:=lt_or_ge x4 0
      ·linarith only[f19,f30,f33_1,f45,f7,h34]
      ·obtain h35|h35:=lt_or_ge x0 1
       ·linarith only[bad,f10,f13,f15,f19,f30,f31,f33,f35,f9,h34,h35]
       ·linarith only[bad,f10,f13,f15,f19,f36,f45,f5,f9,h33,h35]
    ·linarith only[f14,f30,f45,f7]
    ·obtain h36|h36:=lt_or_ge x4 0
     ·linarith only[f14,f19,f33_1,f45,f7,h36]
     ·linarith only[bad,f10,f13,f14,f15,f30,f31,f33,f35,f5,f9,h36]
   ·linarith only[f14,f19,f45,f7,f8]
   ·linarith only[f13,f19_1,f45,f6,f7,f8]
   ·linarith only[f13,f14,f19,f45,f6,f7,f8]
   ·obtain f30|f30|f30:=f30
    ·obtain h37|h37:=lt_or_ge x4 0
     ·linarith only[f33_1,f45,h37]
     ·obtain h38|h38:=lt_or_ge τ 1
      ·obtain h39|h39:=lt_or_ge ρ 0
       ·obtain h40|h40:=lt_or_ge x3 0
        ·obtain h41|h41:=lt_or_ge t 3
         ·linarith only[f19,f31,f6,f8,h39,h41]
         ·obtain h42|h42:=lt_or_ge x4 1
          ·linarith only[f19,f30,f33_1,h38,h39,h42]
          ·linarith only[bad,f10,f15,f19,f30,f31,f33,f35,f4_1,f8,f9,h42]
        ·linarith only[f12,h39,h40]
       ·linarith only[bad,f10,f13,f15,f30,f31,f35,f5,f9,h37,h38,h39]
      ·obtain h43|h43:=lt_or_ge x2 1
       ·linarith only[f11_1,h38,h43]
       ·obtain h44|h44:=lt_or_ge x3 0
        ·obtain h45|h45:=lt_or_ge a 6
         ·obtain f20|f20:=f20
          ·linarith only[f20,h38]
          ·linarith only[bad,f10,f11,f15,f20,f31,f33,f35,f4_1,f9,h37,h43,h45]
         ·linarith only[bad,f10,f11,f16,f19,f30,f31,f35,f4_1,f9,h37,h43,h45]
        ·linarith only[bad,f10,f11,f12,f16,f19_1,f31,f35,f45,f4_1,f9,h37,h43,h44]
    ·obtain h46|h46:=lt_or_ge x2 1
     ·linarith only[f11_1,f30,h46]
     ·obtain h47|h47:=lt_or_ge x4 0
      ·linarith only[f33_1,f45,h47]
      ·obtain h48|h48:=lt_or_ge x3 0
       ·obtain h49|h49:=lt_or_ge H 6
        ·obtain f20|f20:=f20
         ·linarith only[f20,f30]
         ·obtain h50|h50:=lt_or_ge a 6
          ·linarith only[bad,f10,f11,f15,f20,f31,f33,f35,f3_1,f9,g2_1,h46,h47,h50]
          ·linarith only[bad,f10,f11,f16,f19,f31,f35,f4_1,f9,h46,h47,h49,h50]
        ·obtain h51|h51:=lt_or_ge x1 3
         ·obtain f20|f20:=f20
          ·linarith only[f20,f30]
          ·linarith only[bad,f10,f11,f16,f20,f33,f35,f4_1,f9,g2_1,h46,h47,h49,h51]
         ·linarith only[bad,f10,f11,f14,f16,f19,f31,f35,f3_1,f4_1,f9,h46,h47,h51]
       ·linarith only[bad,f10,f11,f12,f16,f19_1,f31,f35,f45,f4_1,f9,h46,h47,h48]
    ·obtain h52|h52:=lt_or_ge x4 0
     ·linarith only[f33_1,f45,h52]
     ·linarith only[bad,f10,f13,f14,f15,f30,f31,f33,f35,f5,f9,h52]
   ·obtain h53|h53:=lt_or_ge ρ 1
    ·obtain h54|h54:=lt_or_ge x2 1
     ·obtain f30|f30|f30:=f30
      ·obtain h55|h55:=lt_or_ge ρ 0
       ·obtain h56|h56:=lt_or_ge x3 0
        ·obtain h57|h57:=lt_or_ge t 3
         ·linarith only[f19,f31,f6,f8,h55,h57]
         ·linarith only[bad,f10,f15,f19,f30,f31,f35,f45,f4_1,f6_1,f9,gdv,h54,h57]
        ·linarith only[f12,h55,h56]
       ·linarith only[bad,f10,f13,f15,f19,f30,f35,f45,f5,f9,gdv,h54,h55]
      ·linarith only[f11_1,f30,h54]
      ·linarith only[bad,f10,f13,f14,f15,f19,f30,f35,f45,f5,f9,h53]
     ·obtain h58|h58:=lt_or_ge x1 1
      ·linarith only[f11,f14,g2_1,h53,h54,h58]
      ·obtain h59|h59:=lt_or_ge ρ 0
       ·obtain h60|h60:=lt_or_ge x3 0
        ·obtain h61|h61:=lt_or_ge H 5
         ·linarith only[bad,f10,f11,f12_1,f16,f19,f31,f35,f45,f4_1,f9,h54,h60,h61]
         ·obtain h62|h62:=lt_or_ge ρ (-1)
          ·linarith only[bad,f10,f11,f14,f16,f19,f31,f35,f45,f4_1,f9,h54,h62]
          ·obtain h63|h63:=lt_or_ge a 5
           ·linarith only[f11,f14,h54,h59,h63]
           ·obtain h64|h64:=lt_or_ge x4 0
            ·linarith only[bad,f10,f14,f16,f19,f31,f45,f48,f4_1,f9,h59,h64]
            ·linarith only[bad,f10,f16,f19_1,f31,f33,f35,f4_1,f9,h62,h63,h64]
        ·linarith only[f12,h59,h60]
       ·obtain h65|h65:=lt_or_ge x2 2
        ·linarith only[bad,f10,f14,f15,f19,f31,f3_1,f48,f9,gdv,h58,h59,h65]
        ·linarith only[bad,f10,f11,f14,f16,f19,f31,f48,f4_1,f9,h53,h65]
    ·obtain f104|f104|f104:=f104
     ·obtain h66|h66:=lt_or_ge x2 2
      ·linarith only[bad,f10,f11_1,f13,f15,f19_1,f48,f5,f7,f9,h53,h66]
      ·linarith only[f104,f11,h66]
     ·linarith only[bad,f10,f104,f14,f16,f19,f31,f48,f4_1,f5,f9]
     ·linarith only[bad,f10,f104,f14,f19,f31,f48,f4_1,f5,f9,h53]
  ·obtain f45|f45|f45|f45|f45|f45|f45|f45:=f45
   ·obtain f30|f30|f30:=f30
    ·obtain h67|h67:=lt_or_ge ρ 0
     ·obtain h68|h68:=lt_or_ge x3 0
      ·obtain h69|h69:=lt_or_ge t 3
       ·linarith only[f19,f31,f6,f8,h67,h69]
       ·obtain h70|h70:=lt_or_ge x4 1
        ·linarith only[f19,f30,f33_1,f45,h67,h70]
        ·linarith only[bad,f10,f15,f19,f30,f31,f33,f35,f4_1,f8,f9,h70]
      ·linarith only[f12,h67,h68]
     ·obtain h71|h71:=lt_or_ge x4 0
      ·linarith only[f19,f30,f33_1,f45,f7,h71]
      ·linarith only[bad,f10,f13,f15,f30,f31,f35,f45,f5,f9,h67,h71]
    ·linarith only[f30,f45]
    ·obtain h72|h72:=lt_or_ge x4 0
     ·linarith only[f14,f19,f33_1,f45,f7,h72]
     ·linarith only[bad,f10,f13,f14,f15,f30,f31,f35,f45,f5,f9,h72]
   ·linarith only[f13,f19,f45,f6,f7]
   ·obtain f30|f30|f30:=f30
    ·obtain h73|h73:=lt_or_ge ρ 0
     ·linarith only[f30,f45,f8,h73]
     ·obtain h74|h74:=lt_or_ge x4 0
      ·linarith only[f19,f30,f33_1,f45,f7,h74]
      ·obtain h75|h75:=lt_or_ge x0 1
       ·linarith only[bad,f10,f13,f15,f19,f30,f31,f33,f35,f9,h74,h75]
       ·linarith only[bad,f10,f13,f15,f19,f36,f45,f5,f9,h73,h75]
    ·linarith only[f14,f30,f45,f7]
    ·obtain h76|h76:=lt_or_ge x4 0
     ·linarith only[f14,f19,f33_1,f45,f7,h76]
     ·linarith only[bad,f10,f13,f14,f15,f30,f31,f33,f35,f5,f9,h76]
   ·linarith only[f14,f19,f45,f7,f8]
   ·linarith only[f13,f19_1,f45,f6,f7,f8]
   ·linarith only[f13,f14,f19,f45,f6,f7,f8]
   ·obtain f30|f30|f30:=f30
    ·obtain h77|h77:=lt_or_ge x4 0
     ·linarith only[f33_1,f45,h77]
     ·obtain h78|h78:=lt_or_ge τ 1
      ·obtain h79|h79:=lt_or_ge ρ 0
       ·obtain h80|h80:=lt_or_ge x3 0
        ·obtain h81|h81:=lt_or_ge t 3
         ·linarith only[f19,f31,f6,f8,h79,h81]
         ·obtain h82|h82:=lt_or_ge x4 1
          ·linarith only[f19,f30,f33_1,h78,h79,h82]
          ·linarith only[bad,f10,f15,f19,f30,f31,f33,f35,f4_1,f8,f9,h82]
        ·linarith only[f12,h79,h80]
       ·linarith only[bad,f10,f13,f15,f30,f31,f35,f5,f9,h77,h78,h79]
      ·obtain f20|f20:=f20
       ·linarith only[f20,h78]
       ·obtain h83|h83:=lt_or_ge x2 1
        ·linarith only[f11_1,h78,h83]
        ·linarith only[bad,f10,f11,f16,f20,f30,f31,f45,f48,f4_1,f6,f9,h83]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain h84|h84:=lt_or_ge x2 1
      ·linarith only[f11_1,f30,h84]
      ·linarith only[bad,f10,f11,f14,f16,f20,f31,f45,f48,f4_1,f6,f9,h84]
    ·obtain h85|h85:=lt_or_ge x4 0
     ·linarith only[f33_1,f45,h85]
     ·linarith only[bad,f10,f13,f14,f15,f30,f31,f33,f35,f5,f9,h85]
   ·obtain h86|h86:=lt_or_ge ρ 1
    ·obtain h87|h87:=lt_or_ge x2 1
     ·obtain f30|f30|f30:=f30
      ·obtain h88|h88:=lt_or_ge ρ 0
       ·obtain h89|h89:=lt_or_ge x3 0
        ·obtain h90|h90:=lt_or_ge t 3
         ·linarith only[f19,f31,f6,f8,h88,h90]
         ·linarith only[bad,f10,f15,f19,f30,f31,f35,f45,f4_1,f6_1,f9,gdv,h87,h90]
        ·linarith only[f12,h88,h89]
       ·linarith only[bad,f10,f13,f15,f19,f30,f35,f45,f5,f9,gdv,h87,h88]
      ·linarith only[f11_1,f30,h87]
      ·linarith only[bad,f10,f13,f14,f15,f19,f30,f35,f45,f5,f9,h86]
     ·obtain h91|h91:=lt_or_ge x1 1
      ·linarith only[f11,f14,g2_1,h86,h87,h91]
      ·obtain h92|h92:=lt_or_ge ρ 0
       ·obtain h93|h93:=lt_or_ge x3 0
        ·obtain h94|h94:=lt_or_ge H 5
         ·linarith only[bad,f10,f11,f12_1,f16,f19,f31,f48,f4_1,f6,f9,h87,h93,h94]
         ·linarith only[bad,f10,f11,f14,f16,f19,f31,f48,f4_1,f6,f9,h87,h94]
        ·linarith only[f12,h92,h93]
       ·obtain h95|h95:=lt_or_ge x2 2
        ·linarith only[bad,f10,f14,f15,f19,f31,f3_1,f48,f6,f9,gdv,h91,h92,h95]
        ·linarith only[bad,f10,f11,f14,f16,f19,f31,f48,f4_1,f6,f9,h86,h95]
    ·obtain f104|f104|f104:=f104
     ·obtain h96|h96:=lt_or_ge x2 2
      ·linarith only[bad,f10,f11_1,f13,f15,f19,f48,f5,f6,f7,f9,h86,h96]
      ·linarith only[f104,f11,h96]
     ·obtain h97|h97:=lt_or_ge x2 3
      ·linarith only[f104,f11_1,h97]
      ·obtain h98|h98:=lt_or_ge x4 (-4)
       ·obtain h99|h99:=lt_or_ge φ 5
        ·linarith only[bad,f10,f13,f14,f16,f19,f45,f48,f5,f6,f9,h98,h99]
        ·obtain h100|h100:=lt_or_ge xC 5
         ·linarith only[f14,f16,f19,f45,f7,h100,h98]
         ·obtain h101|h101:=lt_or_ge x2 4
          ·linarith only[f11_1,f14,f19,f45,f7,h101,h98]
          ·obtain f108|f108|f108:=f108
           ·linarith only[f108,f11,h101]
           ·linarith only[bad,f10,f108,f14,f16,f19,f31,f48,f4_1,f5,f6,f9]
           ·linarith only[bad,f10,f108,f11,f14,f19,f31,f48,f4_1,f5,f6,f9,h101]
       ·linarith only[bad,f10,f11,f14,f16,f31,f33,f48,f4_1,f5,f6,f9,h97,h98]
     ·obtain h102|h102:=lt_or_ge x3 1
      ·obtain h103|h103:=lt_or_ge x4 (-2)
       ·linarith only[bad,f10,f104,f12_1,f14,f19,f31,f45,f48,f4_1,f6,f9,h102,h103]
       ·linarith only[bad,f10,f104,f14,f31,f33,f48,f5,f6,f7,f9,h103,h86]
      ·linarith only[bad,f10,f104,f12,f14,f19,f31,f48,f4_1,f5,f6,f9,h102]
 ·obtain f30|f30|f30:=f30
  ·obtain h104|h104:=lt_or_ge t 1
   ·obtain h105|h105:=lt_or_ge x4 0
    ·linarith only[bad,f10,f13,f15,f19,f31,f33_1,f36,f5,f7,f9,h105]
    ·linarith only[bad,f10,f13,f15,f19,f30,f33,f35,f5,f6,f9,h104,h105]
   ·obtain h106|h106:=lt_or_ge x1 1
    ·obtain f20|f20:=f20
     ·obtain h107|h107:=lt_or_ge ρ 0
      ·linarith only[f30,f8,g2_1,h106,h107]
      ·linarith only[bad,f10,f15,f19_1,f20,f30,f36,f5,f6_1,f9,h104,h107]
     ·linarith only[bad,f10,f15,f20,f31,f36,f4_1,f6_1,f8,f9,g2_1,h104,h106]
    ·obtain h108|h108:=lt_or_ge x3 0
     ·obtain h109|h109:=lt_or_ge y 1
      ·obtain h110|h110:=lt_or_ge t 2
       ·linarith only[f12_1,f13,f19,f31,f6,f8,h108,h110]
       ·obtain h111|h111:=lt_or_ge x1 2
        ·linarith only[f12_1,f31,f6_1,f8,g2_1,h108,h109,h110,h111]
        ·linarith only[bad,f10,f13,f15,f31,f36,f3_1,f4_1,f8,f9,h109,h111]
      ·obtain f20|f20:=f20
       ·obtain h112|h112:=lt_or_ge ρ (-1)
        ·obtain h113|h113:=lt_or_ge x4 2
         ·linarith only[f13,f30,f31,f33_1,h109,h112,h113]
         ·obtain h114|h114:=lt_or_ge a 6
          ·linarith only[f13,f19_1,f31,f8,h112,h114]
          ·obtain h115|h115:=lt_or_ge x1 3
           ·linarith only[g2_1,h114,h115]
           ·linarith only[bad,f10,f13,f15,f19_1,f31,f36,f3_1,f4_1,f8,f9,h115]
        ·obtain h116|h116:=lt_or_ge x0 1
         ·linarith only[bad,f10,f13,f15,f20,f30,f36,f9,h109,h116]
         ·linarith only[bad,f10,f13,f15,f20,f36,f3_1,f9,h106,h109,h112,h116]
       ·linarith only[f20,h109]
     ·linarith only[bad,f10,f12,f13,f15,f19_1,f31,f36,f3_1,f4,f9,h106,h108]
  ·linarith only[bad,f10,f13,f15,f19_1,f30,f31,f36,f4_1,f5,f9]
  ·obtain h117|h117:=lt_or_ge x4 0
   ·linarith only[bad,f10,f13,f15,f19,f31,f33_1,f36,f5,f7,f9,h117]
   ·obtain f20|f20:=f20
    ·obtain h118|h118:=lt_or_ge t 1
     ·linarith only[bad,f10,f13,f14,f15,f20,f30,f35,f5,f6,f9,h117,h118]
     ·linarith only[bad,f10,f14,f15,f19_1,f20,f30,f36,f5,f6_1,f9,h118]
    ·linarith only[bad,f10,f13,f15,f20,f30,f31,f35,f5,f8,f9,h117]
 ·obtain f30|f30|f30:=f30
  ·obtain h119|h119:=lt_or_ge y 1
   ·obtain h120|h120:=lt_or_ge t 1
    ·linarith only[bad,f10,f13,f15,f19,f30,f31,f36,f5,f6,f9,h120]
    ·obtain h121|h121:=lt_or_ge ρ 0
     ·linarith only[bad,f10,f13,f15,f31,f36,f4_1,f8,f9,h119,h121]
     ·linarith only[bad,f10,f15,f30,f31,f36,f5,f6_1,f9,h119,h120,h121]
   ·obtain f20|f20:=f20
    ·obtain h122|h122:=lt_or_ge x1 1
     ·obtain h123|h123:=lt_or_ge ρ 0
      ·linarith only[f30,f8,g2_1,h122,h123]
      ·linarith only[bad,f10,f13,f15,f20,f30,f36,f5,f9,h119,h123]
     ·linarith only[bad,f10,f13,f15,f19_1,f31,f36,f3_1,f4_1,f8,f9,h122]
    ·linarith only[f20,h119]
  ·linarith only[bad,f10,f13,f15,f19_1,f30,f31,f36,f4_1,f5,f9]
  ·obtain h124|h124:=lt_or_ge x4 0
   ·linarith only[f19,f31,f33_1,f7,h124]
   ·obtain f20|f20:=f20
    ·obtain h125|h125:=lt_or_ge t 1
     ·linarith only[bad,f10,f13,f14,f15,f20,f30,f35,f5,f6,f9,h124,h125]
     ·linarith only[bad,f10,f14,f15,f19_1,f20,f30,f36,f5,f6_1,f9,h125]
    ·linarith only[bad,f10,f13,f14,f15,f20,f30,f33,f35,f5,f9,h124]
theorem bpSzero1k4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=0):
 0  ≤  437757*((8*a+20*ρ-8*τ))+497944*(H)+338678*(y)-697940*(τ)+745280*(ucQ76 2 τ)+400002*(φ)+107903*(i)+426875*(m)-1689698*((a%2))+0:=by
 have hL:=bpLzero1k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFzero4 s dv info lev)
 linarith only[hL]
theorem bpCzero1 {j:ℕ} (lev:j=0) :
 uAC676 ⟨437757,497944,0,338678,-697940,745280,400002⟩ bpRzero1 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=bpSzero1k0 s div info lev
  norm_num [bpRzero1,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSzero1k1 s div info lev
  norm_num [bpRzero1,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSzero1k2 s div info lev
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [bpRzero1,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=bpSzero1k3 s div info lev
  norm_num [bpRzero1,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSzero1k4 s div info lev
  norm_num [bpRzero1,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem bpEzero1 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U≤W+n0+n1)
 (paid:bpRzero1.total
  ((⟨437757,497944,0,338678,-697940,745280,400002⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 bpRzero1
   4200000 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[bpRzero1,Rate.total, Mix.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
def bpRj10 : Rate:=⟨7271588,4827139,393693,1782685,5679,728414,22467⟩
theorem bpLj10k0 (H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ:ℤ) (hh:bpHj10 H a i m t x0 x1 x2 x3 x4 x5 xC y ρ τ φ) :
 0 ≤ 1022216*H+2977784*a+5679*i+22467*m-1782685*x0+1566656*xC+133334*y+7444460*ρ-4200000*τ+200003*φ+7271588:=by
 obtain ⟨_,_,_,⟨_,f4_1⟩,f5,⟨f6,f6_1⟩,f7,_,f9,f10,⟨f11,f11_1⟩,f13,f14,f15,f16,⟨f19,f19_1⟩,f20,f22,f23,⟨_,f26_1⟩,f27,f28,_,_,_,_,f39,_,_,_,_,⟨f113,f113_1⟩,_,f104,_,_,_,_,_,_,_,_,_,_⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1022216*H-2977784*a-5679*i-22467*m+1782685*x0-1566656*xC-133334*y-7444460*ρ+4200000*τ-200003*φ-7271589 := by clear * - bad0;omega
 obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
 ·obtain f22|f22:=f22
  ·linarith only[f20,f22]
  ·obtain h1|h1:=lt_or_ge x2 0
   ·linarith only[f13,f19,f26_1,f6,f7,h1]
   ·linarith only[bad,f10,f13,f14,f15,f19,f20,f22,f27,f4_1,f6_1,f9,h1]
 ·obtain f23|f23|f23:=f23
  ·linarith only[f20,f23]
  ·linarith only[bad,f10,f13,f15,f16,f20_1,f23,f28,f4_1,f5,f9]
  ·obtain f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39|f39:=f39
   ·linarith only[f20,f39]
   ·linarith only[f13,f20_1,f39,f6,f7]
   ·linarith only[f14,f20,f39,f7]
   ·linarith only[f14,f20,f20_1,f39,f7]
   ·linarith only[f13,f19_1,f20,f39,f6,f7]
   ·linarith only[f13,f14,f20,f20_1,f39,f6,f7]
   ·linarith only[bad,f10,f14,f15,f19_1,f20,f23,f28,f39,f4_1,f9]
   ·obtain h2|h2:=lt_or_ge φ 2
    ·obtain h3|h3:=lt_or_ge τ 2
     ·obtain h4|h4:=lt_or_ge x1 1
      ·linarith only[f11_1,f20,h4]
      ·linarith only[f11,h3,h4]
     ·linarith only[bad,f10,f14,f16,f19_1,f39,f4_1,f5,f6_1,f9,h2,h3]
    ·obtain h5|h5:=lt_or_ge ρ 0
     ·linarith only[bad,f10,f14,f15,f16,f20_1,f23,f4_1,f9,h2,h5]
     ·obtain h6|h6:=lt_or_ge x3 (-1)
      ·obtain f104|f104|f104:=f104
       ·obtain h7|h7:=lt_or_ge x1 2
        ·linarith only[f113_1,f11_1,f14,f20_1,f7,h6,h7]
        ·linarith only[f104,f11,h7]
       ·linarith only[bad,f10,f104,f14,f16,f19_1,f23,f39,f4_1,f5,f6_1,f9]
       ·linarith only[bad,f10,f104,f113_1,f14,f20_1,f23,f39,f4_1,f5,f6_1,f9,h6]
      ·obtain h8|h8:=lt_or_ge t 1
       ·linarith only[bad,f10,f113,f13,f15,f19_1,f5,f6,f9,h2,h5,h6,h8]
       ·linarith only[bad,f10,f113,f15,f16,f19_1,f4_1,f6_1,f9,h2,h5,h6,h8]
   ·obtain h9|h9:=lt_or_ge φ 4
    ·obtain h10|h10:=lt_or_ge ρ 0
     ·linarith only[bad,f10,f14,f15,f20,f20_1,f23,f39,f4_1,f6_1,f9,h10]
     ·linarith only[bad,f10,f14,f15,f20_1,f23,f39,f5,f6_1,f9,h10,h9]
    ·obtain h11|h11:=lt_or_ge ρ 0
     ·linarith only[bad,f10,f14,f15,f16,f20_1,f23,f4_1,f9,h11,h9]
     ·obtain h12|h12:=lt_or_ge x3 (-1)
      ·linarith only[bad,f10,f113_1,f14,f16,f20_1,f23,f39,f4_1,f5,f6_1,f9,h12]
      ·obtain h13|h13:=lt_or_ge t 1
       ·linarith only[bad,f10,f113,f13,f15,f19_1,f5,f6,f9,h11,h12,h13,h9]
       ·linarith only[bad,f10,f113,f15,f16,f19_1,f4_1,f6_1,f9,h11,h12,h13,h9]
   ·linarith only[bad,f10,f14,f15,f16,f19_1,f23,f39,f4_1,f5,f9]
   ·obtain h14|h14:=lt_or_ge ρ 0
    ·linarith only[bad,f10,f14,f15,f19_1,f20,f23,f39,f4_1,f9,h14]
    ·linarith only[bad,f10,f14,f15,f16,f19_1,f23,f39,f5,f9,h14]
   ·obtain h15|h15:=lt_or_ge φ 3
    ·obtain h16|h16:=lt_or_ge ρ 0
     ·linarith only[bad,f10,f14,f15,f19_1,f20,f23,f39,f4_1,f9,h16]
     ·obtain h17|h17:=lt_or_ge t 1
      ·linarith only[bad,f10,f13,f15,f19_1,f39,f5,f6,f9,h15,h16,h17]
      ·linarith only[bad,f10,f15,f16,f19_1,f39,f4_1,f6_1,f9,h15,h16,h17]
    ·obtain h18|h18:=lt_or_ge ρ 0
     ·linarith only[bad,f10,f14,f15,f16,f20_1,f23,f4_1,f9,h15,h18]
     ·obtain h19|h19:=lt_or_ge x3 (-1)
      ·obtain f104|f104|f104:=f104
       ·linarith only[bad,f10,f104,f113_1,f14,f16,f20_1,f23,f39,f5,f9,h19]
       ·linarith only[bad,f10,f104,f14,f16,f19_1,f23,f39,f4_1,f5,f9]
       ·linarith only[bad,f10,f104,f113_1,f14,f20_1,f23,f39,f4_1,f5,f9,h19]
      ·obtain h20|h20:=lt_or_ge t 1
       ·linarith only[bad,f10,f113,f13,f15,f19_1,f5,f6,f9,h15,h18,h19,h20]
       ·linarith only[bad,f10,f113,f15,f16,f19_1,f4_1,f6_1,f9,h15,h18,h19,h20]
theorem bpSj10k0 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  ≤  372223*((8*a+20*ρ-8*τ))+1022216*(H)+133334*(y)-1222216*(τ)+1566656*(ucQ76 2 τ)+200003*(φ)+5679*(i)+22467*(m)-1782685*((a%2))+7271588:=by
 have hL:=bpLj10k0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFj10 s dv info lev)
 linarith only[hL]
theorem bpLj10k1 (H a i m t x0 x1 x2 x3 x4 x5 x6 xC y ρ τ φ:ℤ) (hh:bpHj11 H a i m t x0 x1 x2 x3 x4 x5 x6 xC y ρ τ φ) :
 0 ≤ 1022216*H+2977784*a+5679*i+22467*m-1782685*x0+1566656*xC+133334*y+7444460*ρ-4200000*τ+200003*φ+4827139:=by
 obtain ⟨_,_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,⟨f19,f19_1⟩,f20,_,_,f24,f26,_,⟨f31,f31_1⟩,⟨f32,f32_1⟩,f33,f34,_,_,_,_,f45,_,_,⟨f111,_⟩,_,_,_,_,_,_,⟨gC,gC_1⟩,_,⟨g2,g2_1⟩,_,⟨_,g4_1⟩,⟨g5,_⟩,_,_⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1022216*H-2977784*a-5679*i-22467*m+1782685*x0-1566656*xC-133334*y-7444460*ρ+4200000*τ-200003*φ-4827140 := by clear * - bad0;omega
 obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
 ·obtain f24|f24:=f24
  ·obtain f26|⟨f26,f26_1⟩:=f26
   ·obtain h1|h1:=lt_or_ge x5 0
    ·linarith only[f13,f19,f32_1,f6,f7,h1]
    ·obtain h2|h2:=lt_or_ge ρ (-1)
     ·obtain h3|h3:=lt_or_ge x1 2
      ·linarith only[f26,f8,g2_1,h2,h3]
      ·obtain h4|h4:=lt_or_ge x5 1
       ·linarith only[f13,f19,f26,f32_1,f6,f8,h2,h4]
       ·obtain h5|h5:=lt_or_ge x4 2
        ·linarith only[f19,f20,f24,f31_1,h2,h5]
        ·linarith only[bad,f10,f13,f15,f20,f20_1,f24,f31,f34,f4_1,f9,h5]
     ·obtain h6|h6:=lt_or_ge x3 0
      ·obtain h7|h7:=lt_or_ge a 2
       ·linarith only[f12_1,f26,f8,h6,h7]
       ·linarith only[bad,f10,f13,f15,f19,f20,f33,f4_1,f6_1,f9,h1,h2,h7]
      ·linarith only[bad,f10,f12,f15,f20,f20_1,f32,f33,f5,f6_1,f7,f9,h1,h6]
   ·linarith only[f20,f26_1]
  ·obtain f26|⟨f26,f26_1⟩:=f26
   ·obtain h8|h8:=lt_or_ge x3 0
    ·linarith only[bad,f10,f12_1,f15,f19,f20,f24,f26,f34,f4_1,f9,h8]
    ·linarith only[bad,f10,f12,f13,f15,f19,f20,f34,f5,f7,f9,h8]
   ·linarith only[f20,f26_1]
 ·obtain f26|⟨f26,f26_1⟩:=f26
  ·obtain h9|h9:=lt_or_ge t 1
   ·obtain h10|h10:=lt_or_ge x5 0
    ·linarith only[f13,f20_1,f32_1,f6,f7,h10]
    ·obtain h11|h11:=lt_or_ge ρ 1
     ·linarith only[f13,f20,f20_1,f26,f6,h11,h9]
     ·obtain h12|h12:=lt_or_ge x3 1
      ·obtain h13|h13:=lt_or_ge x4 (-2)
       ·linarith only[f12_1,f13,f20_1,f26,f31_1,f6,h12,h13,h9]
       ·linarith only[bad,f10,f13,f16,f19_1,f31,f33,f5,f6,f9,h10,h11,h13,h9]
      ·linarith only[bad,f10,f12,f13,f16,f20_1,f26,f33,f5,f6,f9,h10,h12,h9]
   ·obtain h14|h14:=lt_or_ge x1 1
    ·obtain h15|h15:=lt_or_ge ρ 1
     ·obtain h16|h16:=lt_or_ge x4 0
      ·linarith only[f20_1,f26,f31_1,g2_1,h14,h15,h16]
      ·linarith only[bad,f10,f15,f19_1,f20,f34,f4_1,f6_1,f9,g2_1,g5,h14,h16,h9]
     ·obtain h17|h17:=lt_or_ge x3 1
      ·obtain h18|h18:=lt_or_ge x6 1
       ·linarith only[bad,f10,f16,f19_1,f34,f5,f6_1,f7,f9,gC,h15,h18,h9]
       ·linarith only[bad,f10,f12_1,f19_1,f26,f34,f4_1,f6_1,f9,g2_1,gC_1,h14,h17,h18,h9]
      ·obtain h19|h19:=lt_or_ge x2 4
       ·linarith only[bad,f10,f11_1,f12,f16,f19_1,f26,f34,f5,f6_1,f9,h17,h19,h9]
       ·obtain h20|h20:=lt_or_ge x6 2
        ·linarith only[f11,f16,gC,h19,h20]
        ·linarith only[bad,f10,f16,f19_1,f26,f3,f34,f4_1,f6_1,f9,gC_1,h14,h20,h9]
    ·obtain h21|h21:=lt_or_ge t 2
     ·obtain h22|h22:=lt_or_ge ρ 0
      ·linarith only[f13,f20,f20_1,f26,f6,h21,h22]
      ·obtain h23|h23:=lt_or_ge x2 2
       ·linarith only[bad,f10,f11_1,f13,f15,f20_1,f34,f3_1,f4,f9,h14,h22,h23]
       ·obtain h24|h24:=lt_or_ge x6 1
        ·linarith only[f11,f16,gC,h23,h24]
        ·linarith only[bad,f10,f111,f13,f16,f20_1,f26,f34,f3_1,f9,gC_1,h14,h21,h24]
     ·obtain h25|h25:=lt_or_ge x1 2
      ·obtain h26|h26:=lt_or_ge x5 1
       ·linarith only[f32_1,h21,h26]
       ·obtain h27|h27:=lt_or_ge x3 0
        ·obtain h28|h28:=lt_or_ge τ 2
         ·obtain h29|h29:=lt_or_ge x2 1
          ·linarith only[f11_1,f20,h29]
          ·linarith only[f11,h28,h29]
         ·linarith only[f12_1,f26,g2_1,h25,h27,h28]
        ·obtain h30|h30:=lt_or_ge x6 1
         ·linarith only[bad,f10,f12,f16,f19_1,f32,f33,f3_1,f6_1,f9,g2,gC,h14,h26,h27,h30]
         ·obtain h31|h31:=lt_or_ge x4 (-3)
          ·obtain h32|h32:=lt_or_ge xC 5
           ·linarith only[f16,f20_1,f26,f31_1,g2,h14,h31,h32]
           ·obtain h33|h33:=lt_or_ge x2 4
            ·linarith only[f11_1,f20_1,f26,f31_1,g2,h14,h31,h33]
            ·linarith only[bad,f10,f11,f16,f19_1,f26,f32,f33,f3_1,f6_1,f9,g2_1,h25,h26,h33]
          ·linarith only[bad,f10,f19_1,f26,f31,f32,f33,f3_1,f6_1,f9,g2_1,gC_1,h25,h26,h30,h31]
      ·obtain f24|f24:=f24
       ·obtain h34|h34:=lt_or_ge t 3
        ·obtain h35|h35:=lt_or_ge x5 1
         ·linarith only[f32_1,h21,h35]
         ·obtain h36|h36:=lt_or_ge x3 0
          ·obtain h37|h37:=lt_or_ge ρ (-1)
           ·linarith only[f13,f20,f20_1,f24,f6,h34,h37]
           ·obtain h38|h38:=lt_or_ge x4 0
            ·linarith only[f12_1,f13,f20_1,f24,f31_1,f6,h34,h36,h38]
            ·linarith only[bad,f10,f111,f13,f15,f19_1,f31,f33,f3_1,f9,h25,h34,h35,h37,h38]
          ·obtain h39|h39:=lt_or_ge x2 3
           ·linarith only[bad,f10,f11_1,f12,f13,f16,f20_1,f33,f3_1,f4,f9,h25,h34,h35,h36,h39]
           ·linarith only[bad,f10,f11,f111,f13,f16,f20_1,f24,f33,f3_1,f9,h25,h34,h35,h39]
        ·obtain h40|h40:=lt_or_ge x1 3
         ·obtain h41|h41:=lt_or_ge ρ (-1)
          ·linarith only[f20,f24,g2_1,h40,h41]
          ·obtain h42|h42:=lt_or_ge x3 0
           ·obtain h43|h43:=lt_or_ge x2 2
            ·linarith only[bad,f10,f11_1,f15,f19_1,f34,f3_1,f6_1,f9,g2,h25,h34,h41,h43]
            ·linarith only[f11,f12_1,f24,g2_1,h40,h42,h43]
           ·obtain h44|h44:=lt_or_ge x4 (-2)
            ·obtain h45|h45:=lt_or_ge ρ 1
             ·linarith only[f20_1,f24,f31_1,g2_1,h40,h44,h45]
             ·linarith only[bad,f10,f16,f19_1,f24,f34,f3_1,f6_1,f9,g2_1,h34,h40,h45]
            ·linarith only[bad,f10,f12,f16,f19_1,f31,f34,f3_1,f6_1,f9,g2_1,h25,h34,h42,h44]
         ·obtain h46|h46:=lt_or_ge t 4
          ·obtain h47|h47:=lt_or_ge x4 1
           ·obtain h48|h48:=lt_or_ge ρ (-1)
            ·linarith only[f13,f20_1,f24,f31_1,f6,h46,h47,h48]
            ·linarith only[bad,f10,f111,f13,f16,f20_1,f24,f34,f3_1,f9,h40,h46,h48]
           ·linarith only[bad,f10,f111,f13,f15,f20_1,f24,f31,f34,f3_1,f9,h40,h46,h47]
          ·obtain h49|h49:=lt_or_ge x1 4
           ·obtain h50|h50:=lt_or_ge x5 2
            ·linarith only[f32_1,h46,h50]
            ·obtain h51|h51:=lt_or_ge ρ (-2)
             ·linarith only[f20,f24,g2_1,h49,h51]
             ·obtain h52|h52:=lt_or_ge x4 1
              ·obtain h53|h53:=lt_or_ge x2 2
               ·linarith only[f11_1,f20_1,f24,f31_1,g2,h40,h52,h53]
               ·obtain h54|h54:=lt_or_ge x6 1
                ·linarith only[f11,f16,gC,h53,h54]
                ·linarith only[bad,f10,f16,f19_1,f24,f32,f33,f3_1,f6_1,f9,g2_1,gC_1,h49,h50,h54]
              ·linarith only[bad,f10,f15,f19_1,f31,f32,f33,f3_1,f6_1,f9,g2_1,h49,h50,h51,h52]
           ·obtain h55|h55:=lt_or_ge t 5
            ·linarith only[bad,f10,f111,f13,f15,f16,f20_1,f24,f34,f3_1,f9,h49,h55]
            ·obtain h56|h56:=lt_or_ge x1 5
             ·obtain h57|h57:=lt_or_ge x3 (-1)
              ·linarith only[bad,f10,f15,f19_1,f24,f34,f3_1,f6_1,f9,g2_1,g4_1,h55,h56,h57]
              ·linarith only[bad,f10,f12,f16,f19_1,f24,f34,f3_1,f6_1,f9,g2_1,h55,h56,h57]
             ·obtain h58|h58:=lt_or_ge t 6
              ·linarith only[bad,f10,f111,f13,f15,f16,f20_1,f24,f34,f3_1,f9,h56,h58]
              ·obtain h59|h59:=lt_or_ge x1 6
               ·linarith only[bad,f10,f15,f16,f19_1,f24,f34,f3_1,f6_1,f9,g2_1,h58,h59]
               ·linarith only[bad,f10,f13,f15,f16,f20_1,f24,f34,f3_1,f4_1,f9,h59]
       ·linarith only[bad,f10,f15,f16,f20_1,f24,f26,f34,f3_1,f4_1,f9,h25]
  ·obtain h60|h60:=lt_or_ge x5 1
   ·linarith only[bad,f10,f14,f15,f16,f20_1,f26,f32_1,f34,f5,f6,f9,h60]
   ·obtain f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45:=f45
    ·linarith only[f20,f45]
    ·linarith only[f32,f45,h60]
    ·linarith only[f14,f20,f45,f7]
    ·linarith only[f14,f20,f20_1,f45,f7]
    ·linarith only[f19_1,f20,f32,f45,h60]
    ·linarith only[f14,f20,f32,f45,f7,h60]
    ·linarith only[bad,f10,f14,f15,f19_1,f20,f26,f33,f45,f4_1,f6_1,f9,h60]
    ·obtain h61|h61:=lt_or_ge φ 1
     ·linarith only[bad,f10,f14,f15,f19_1,f26,f45,f4_1,f5,f6_1,f9,h61]
     ·linarith only[bad,f10,f14,f15,f16,f20_1,f26,f4_1,f5,f9,h61]
    ·linarith only[bad,f10,f14,f15,f16,f20_1,f26,f45,f4_1,f5,f6_1,f9]
    ·linarith only[bad,f10,f14,f15,f16,f19_1,f26,f32,f45,f4_1,f6_1,f9,h60]
    ·linarith only[bad,f10,f14,f15,f16,f19_1,f26,f45,f4_1,f5,f9]
    ·linarith only[bad,f10,f14,f15,f16,f19_1,f26,f45,f4_1,f5,f9]
theorem bpSj10k1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  ≤  372223*((8*a+20*ρ-8*τ))+1022216*(H)+133334*(y)-1222216*(τ)+1566656*(ucQ76 2 τ)+200003*(φ)+5679*(i)+22467*(m)-1782685*((a%2))+4827139:=by
 have hL:=bpLj10k1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFj11 s dv info lev)
 linarith only[hL]
theorem bpLj10k2 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xA xC y ρ τ φ:ℤ) (hh:bpHj12 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xA xC y ρ τ φ) :
 0 ≤ 1022216*H+2977784*a+5679*i+22467*m-1782685*x0-728414*xA+1566656*xC+133334*y+7444460*ρ-4200000*τ+200003*φ:=by
 obtain ⟨_,_,_,⟨_,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,f13,f14,f15,f16,⟨f19,f19_1⟩,f20,f21,f22,f26,f27,f28,⟨f35,f35_1⟩,⟨f36,f36_1⟩,f37,f38,⟨f39,f39_1⟩,_,⟨_,f42_1⟩,_,_,_,_,f48,f49,_,_,⟨f111,_⟩,_,_,f104,_,_,_,_,_,⟨g1,_⟩,⟨g2,g2_1⟩,_,_,⟨_,g5_1⟩,_,_,_⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1022216*H-2977784*a-5679*i-22467*m+1782685*x0+728414*xA-1566656*xC-133334*y-7444460*ρ+4200000*τ-200003*φ-1 := by clear * - bad0;omega
 obtain ⟨f20,f20_1⟩|⟨f20,f20_1⟩:=f20
 ·obtain f22|f22:=f22
  ·linarith only[f20,f22]
  ·obtain h1|h1:=lt_or_ge t 1
   ·obtain ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
    ·obtain h2|h2:=lt_or_ge x4 0
     ·linarith only[f13,f19,f36_1,f6,f7,h2]
     ·linarith only[bad,f10,f13,f15,f19,f20,f22,f26,f26_1,f37,f5,f9,h1,h2]
    ·linarith only[f13,f19,f26,f6,h1]
   ·obtain h3|h3:=lt_or_ge x1 1
    ·obtain h4|h4:=lt_or_ge ρ 0
     ·linarith only[f22,f8,g2_1,h3,h4]
     ·linarith only[bad,f10,f15,f20,f20_1,f27,f38,f5,f6_1,f7,f9,h1,h4]
    ·obtain h5|h5:=lt_or_ge t 2
     ·obtain h6|h6:=lt_or_ge x3 1
      ·linarith only[f19,f20,f22,f35_1,g2,h3,h6]
      ·linarith only[bad,f10,f111,f13,f15,f20_1,f27,f35,f38,f3_1,f8,f9,h3,h5,h6]
     ·obtain h7|h7:=lt_or_ge x1 2
      ·obtain h8|h8:=lt_or_ge x4 1
       ·linarith only[f36_1,h5,h8]
       ·obtain h9|h9:=lt_or_ge x5 2
        ·linarith only[f19,f20,f22,f39_1,g2,h3,h5,h9]
        ·obtain h10|h10:=lt_or_ge H 2
         ·linarith only[bad,f10,f15,f20_1,f27,f37,f39,f4_1,f6_1,f8,f9,g2_1,h10,h7,h8,h9]
         ·linarith only[bad,f10,f15,f19,f20,f22,f27,f37,f3_1,f6_1,f9,g2_1,h10,h3,h8]
      ·obtain h11|h11:=lt_or_ge t 3
       ·linarith only[bad,f10,f111,f13,f15,f19,f20,f22,f27,f38,f3_1,f9,h11,h7]
       ·obtain h12|h12:=lt_or_ge x1 3
        ·linarith only[bad,f10,f15,f20,f20_1,f22,f27,f38,f3_1,f6_1,f9,g2_1,h11,h12]
        ·obtain h13|h13:=lt_or_ge t 4
         ·linarith only[bad,f10,f111,f13,f15,f19,f20,f22,f27,f38,f3_1,f9,h12,h13]
         ·linarith only[bad,f10,f13,f15,f20,f20_1,f22,f27,f38,f4_1,f6_1,f9,h13]
 ·obtain f28|f28|f28:=f28
  ·obtain f21|f21|f21|f21:=f21
   ·linarith only[f20,f21]
   ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
    ·linarith only[f20,f49]
    ·linarith only[f13,f20_1,f49,f6,f7]
    ·linarith only[f20,f28,f49,f7]
    ·linarith only[f20,f20_1,f28,f49,f7]
    ·linarith only[f13,f19_1,f20,f49,f6,f7]
    ·linarith only[f13,f20,f20_1,f21,f49,f6,f7]
    ·obtain h14|h14:=lt_or_ge x2 1
     ·linarith only[f11_1,f20,h14]
     ·obtain h15|h15:=lt_or_ge t 5
      ·obtain h16|h16:=lt_or_ge x4 2
       ·linarith only[bad,f10,f11,f15,f19_1,f21,f27,f36_1,f38,f49,f4_1,f6,f9,h14,h16]
       ·linarith only[bad,f10,f11,f16,f19_1,f21,f27,f37,f49,f4_1,f6,f9,h14,h15,h16]
      ·linarith only[bad,f10,f11,f16,f19_1,f21,f27,f28,f38,f4_1,f6_1,f9,h14,h15]
    ·obtain h17|h17:=lt_or_ge ρ 1
     ·obtain h18|h18:=lt_or_ge x5 1
      ·linarith only[f20_1,f21,f28,f39_1,f6,h17,h18]
      ·obtain h19|h19:=lt_or_ge a 2
       ·linarith only[f20,f28,h17,h19]
       ·obtain h20|h20:=lt_or_ge x1 1
        ·linarith only[g2_1,h19,h20]
        ·obtain h21|h21:=lt_or_ge x4 2
         ·linarith only[bad,f10,f15,f16,f20_1,f21,f27,f28,f36_1,f3_1,f49,f6,f9,h20,h21]
         ·obtain h22|h22:=lt_or_ge ρ 0
          ·linarith only[bad,f10,f15,f19_1,f21,f27,f28,f37,f49,f4_1,f6_1,f9,h21,h22]
          ·linarith only[bad,f10,f16,f19_1,f21,f27,f28,f36,f49,f4_1,f6_1,f9,h21,h22]
     ·obtain f104|f104|f104:=f104
      ·obtain ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
       ·obtain h23|h23:=lt_or_ge x3 (-1)
        ·linarith only[f104,f20_1,f28,f35_1,f7,h23]
        ·obtain h24|h24:=lt_or_ge t 1
         ·linarith only[f13,f20_1,f6,f7,h24]
         ·linarith only[bad,f10,f16,f19_1,f26,f26_1,f35,f49,f5,f6_1,f9,h17,h23,h24]
       ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
        ·linarith only[f20,f48]
        ·linarith only[f13,f20_1,f26,f48,f6]
        ·linarith only[f20,f26,f48,h17]
        ·linarith only[f20_1,f26,f48,h17]
        ·linarith only[f13,f19_1,f20,f26,f48,f6]
        ·linarith only[f13,f20,f20_1,f26,f48,f6,h17]
        ·obtain h25|h25:=lt_or_ge x3 0
         ·linarith only[bad,f10,f16,f19_1,f26,f27,f35_1,f48,f49,f4_1,f6_1,f9,h17,h25]
         ·linarith only[bad,f10,f13,f15,f19_1,f26,f27,f35,f49,f4_1,f6_1,f9,h17,h25]
        ·obtain h26|h26:=lt_or_ge x2 2
         ·obtain h27|h27:=lt_or_ge x3 0
          ·linarith only[f11_1,f20_1,f26,f35_1,h17,h26,h27]
          ·linarith only[bad,f10,f13,f15,f19_1,f26,f27,f35,f49,f4_1,f6_1,f9,h17,h27]
         ·linarith only[f104,f11,h26]
      ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
       ·linarith only[f104,f48]
       ·linarith only[f13,f20_1,f48,f6,f7]
       ·linarith only[f104,f28,f48,f7]
       ·linarith only[f104,f20_1,f28,f48,f7]
       ·linarith only[f104,f13,f19_1,f48,f6,f7]
       ·linarith only[f104,f13,f20_1,f21,f48,f6,f7]
       ·linarith only[bad,f10,f104,f16,f19_1,f27,f28,f48,f49,f4_1,f6_1,f9,h17]
       ·obtain h28|h28:=lt_or_ge x2 3
        ·linarith only[f104,f11_1,h28]
        ·linarith only[bad,f10,f11,f16,f19_1,f21,f27,f28,f49,f4_1,f5,f6_1,f9,h28]
      ·linarith only[bad,f10,f104,f19_1,f21,f27,f28,f49,f4_1,f5,f6_1,f9,h17]
    ·obtain h29|h29:=lt_or_ge ρ 1
     ·obtain h30|h30:=lt_or_ge x2 1
      ·linarith only[f11_1,f20,h30]
      ·obtain h31|h31:=lt_or_ge x1 1
       ·linarith only[f11,f28,g2_1,h29,h30,h31]
       ·obtain h32|h32:=lt_or_ge x4 2
        ·linarith only[bad,f10,f15,f20_1,f21,f27,f28,f36_1,f3_1,f49,f6,f9,h29,h31,h32]
        ·obtain h33|h33:=lt_or_ge ρ 0
         ·linarith only[bad,f10,f11,f16,f20_1,f21,f27,f28,f49,f4_1,f6_1,f9,h30,h33]
         ·linarith only[bad,f10,f16,f19_1,f21,f27,f28,f36,f49,f4_1,f6_1,f9,h32,h33]
     ·obtain f104|f104|f104:=f104
      ·obtain ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
       ·obtain h34|h34:=lt_or_ge x3 (-1)
        ·linarith only[f104,f20_1,f28,f35_1,f7,h34]
        ·obtain h35|h35:=lt_or_ge t 1
         ·linarith only[f13,f20_1,f6,f7,h35]
         ·linarith only[bad,f10,f16,f19_1,f26,f26_1,f35,f49,f5,f6_1,f9,h29,h34,h35]
       ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
        ·linarith only[f20,f48]
        ·linarith only[f13,f20_1,f26,f48,f6]
        ·linarith only[f20,f26,f48,h29]
        ·linarith only[f20_1,f26,f48,h29]
        ·linarith only[f13,f19_1,f20,f26,f48,f6]
        ·linarith only[f13,f20,f20_1,f26,f48,f6,h29]
        ·linarith only[bad,f10,f13,f16,f19_1,f26,f27,f48,f49,f4_1,f6_1,f9,h29]
        ·obtain h36|h36:=lt_or_ge x2 2
         ·linarith only[bad,f10,f11_1,f13,f15,f20_1,f26,f27,f49,f4_1,f6_1,f9,h29,h36]
         ·linarith only[f104,f11,h36]
      ·linarith only[bad,f10,f104,f16,f20_1,f21,f27,f28,f49,f4_1,f5,f6_1,f9]
      ·linarith only[bad,f10,f104,f20_1,f21,f27,f28,f49,f4_1,f5,f6_1,f9,h29]
    ·obtain h37|h37:=lt_or_ge ρ 1
     ·obtain h38|h38:=lt_or_ge x2 1
      ·linarith only[f11_1,f20,h38]
      ·obtain h39|h39:=lt_or_ge x1 1
       ·linarith only[f11,f28,g2_1,h37,h38,h39]
       ·linarith only[bad,f10,f11,f16,f19_1,f21,f27,f28,f3_1,f49,f4_1,f9,h38,h39]
     ·linarith only[bad,f10,f13,f16,f19_1,f21,f27,f49,f5,f7,f9,h37]
    ·obtain h40|h40:=lt_or_ge ρ 1
     ·obtain h41|h41:=lt_or_ge x2 1
      ·linarith only[f11_1,f20,h41]
      ·obtain h42|h42:=lt_or_ge x1 1
       ·linarith only[f11,f28,g2_1,h40,h41,h42]
       ·linarith only[bad,f10,f11,f16,f19_1,f21,f27,f28,f3_1,f49,f4_1,f9,h41,h42]
     ·obtain ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
      ·linarith only[bad,f10,f13,f16,f19_1,f21,f26_1,f49,f5,f7,f9,h40]
      ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
       ·linarith only[f20,f48]
       ·linarith only[f13,f20_1,f26,f48,f6]
       ·linarith only[f20,f26,f48,h40]
       ·linarith only[f20_1,f26,f48,h40]
       ·linarith only[f13,f19_1,f20,f26,f48,f6]
       ·linarith only[f13,f20,f20_1,f26,f48,f6,h40]
       ·linarith only[bad,f10,f13,f15,f19_1,f26,f27,f48,f49,f4_1,f6_1,f9,h40]
       ·obtain h43|h43:=lt_or_ge x5 0
        ·linarith only[bad,f10,f16,f20_1,f21,f26,f27,f28,f48,f49,f4_1,f6,f9,h43]
        ·linarith only[bad,f10,f13,f15,f19_1,f26,f27,f39,f49,f4_1,f6_1,f9,h40,h43]
    ·obtain h44|h44:=lt_or_ge ρ 1
     ·obtain h45|h45:=lt_or_ge x2 1
      ·linarith only[f11_1,f20,h45]
      ·obtain h46|h46:=lt_or_ge x1 1
       ·linarith only[f11,f28,g2_1,h44,h45,h46]
       ·obtain h47|h47:=lt_or_ge x4 2
        ·linarith only[bad,f10,f15,f20_1,f21,f27,f36_1,f3_1,f49,f4_1,f6,f9,h44,h46,h47]
        ·obtain h48|h48:=lt_or_ge ρ 0
         ·linarith only[bad,f10,f11,f16,f19_1,f21,f27,f28,f49,f4_1,f9,h45,h48]
         ·linarith only[bad,f10,f16,f19_1,f21,f27,f28,f36,f49,f4_1,f6_1,f9,h47,h48]
     ·obtain f104|f104|f104:=f104
      ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
       ·linarith only[f20,f48]
       ·linarith only[f13,f20_1,f48,f6,f7]
       ·linarith only[f20,f48,f7,h44]
       ·linarith only[f20_1,f48,f7,h44]
       ·linarith only[f13,f19_1,f20,f48,f6,f7]
       ·linarith only[f13,f20,f20_1,f48,f6,f7,h44]
       ·obtain h49|h49:=lt_or_ge x3 0
        ·linarith only[bad,f10,f16,f19_1,f27,f35_1,f48,f49,f4_1,f5,f6_1,f9,h44,h49]
        ·linarith only[bad,f10,f13,f15,f19_1,f27,f35,f49,f4_1,f5,f9,h44,h49]
       ·obtain h50|h50:=lt_or_ge x2 2
        ·obtain ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
         ·obtain h51|h51:=lt_or_ge t 1
          ·linarith only[f13,f20_1,f6,f7,h51]
          ·linarith only[bad,f10,f11_1,f15,f19_1,f26,f26_1,f49,f5,f6_1,f9,h44,h50,h51]
         ·obtain h52|h52:=lt_or_ge x3 0
          ·linarith only[f11_1,f20_1,f26,f35_1,h44,h50,h52]
          ·linarith only[bad,f10,f13,f15,f19_1,f26,f27,f35,f49,f4_1,f9,h44,h52]
        ·linarith only[f104,f11,h50]
      ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
       ·linarith only[f104,f48]
       ·linarith only[f13,f20_1,f48,f6,f7]
       ·linarith only[f104,f28,f48,f7]
       ·linarith only[f104,f20_1,f28,f48,f7]
       ·linarith only[f104,f13,f19_1,f48,f6,f7]
       ·linarith only[f104,f13,f20_1,f21,f48,f6,f7]
       ·linarith only[bad,f10,f104,f16,f19_1,f21,f27,f48,f49,f4_1,f6_1,f9,h44]
       ·obtain h53|h53:=lt_or_ge x2 3
        ·linarith only[f104,f11_1,h53]
        ·linarith only[bad,f10,f11,f16,f19_1,f21,f27,f28,f49,f4_1,f5,f9,h53]
      ·linarith only[bad,f10,f104,f19_1,f21,f27,f28,f49,f4_1,f5,f9,h44]
   ·linarith only[bad,f10,f13,f15,f20,f20_1,f21,f27,f38,f4_1,f5,f9]
   ·linarith only[bad,f10,f13,f15,f20,f20_1,f21,f27,f38,f4_1,f5,f9]
  ·linarith only[f20,f28]
  ·obtain f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49|f49:=f49
   ·linarith only[f20,f49]
   ·linarith only[f20_1,f28,f49,f6,f7]
   ·linarith only[f14,f20,f49,f7]
   ·linarith only[f14,f20,f20_1,f49,f7]
   ·linarith only[f19_1,f20,f28,f49,f6,f7]
   ·linarith only[f14,f20,f20_1,f28,f49,f6,f7]
   ·obtain h54|h54:=lt_or_ge x2 1
    ·linarith only[f11_1,f20,h54]
    ·obtain h55|h55:=lt_or_ge x1 2
     ·linarith only[bad,f10,f11,f16,f19_1,f27,f28,f38,f49,f4_1,f9,g2_1,h54,h55]
     ·linarith only[bad,f10,f11,f14,f16,f20_1,f27,f28,f38,f3_1,f4_1,f9,h54,h55]
   ·obtain h56|h56:=lt_or_ge x4 1
    ·obtain ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
     ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
      ·linarith only[f20,f48]
      ·linarith only[f20_1,f28,f48,f6,f7]
      ·linarith only[f14,f20,f48,f7]
      ·linarith only[f14,f20,f20_1,f48,f7]
      ·linarith only[f19_1,f20,f28,f48,f6,f7]
      ·linarith only[f14,f20,f20_1,f28,f48,f6,f7]
      ·obtain h57|h57:=lt_or_ge x3 0
       ·linarith only[f35_1,f36_1,f48,h56,h57]
       ·linarith only[bad,f10,f15,f19_1,f20,f26,f26_1,f28,f35,f38,f5,f9,h57]
      ·obtain h58|h58:=lt_or_ge x5 0
       ·obtain h59|h59:=lt_or_ge x3 (-1)
        ·obtain f104|f104|f104:=f104
         ·linarith only[f104,f14,f20_1,f35_1,f7,h59]
         ·linarith only[bad,f10,f104,f14,f16,f19_1,f26,f26_1,f28,f49,f5,f9,g5_1,h56]
         ·linarith only[bad,f10,f104,f14,f20_1,f26,f26_1,f28,f35_1,f49,f5,f9,g5_1,h56,h59]
        ·linarith only[f20_1,f28,f35,f48,f6,f7,h58,h59]
       ·obtain h60|h60:=lt_or_ge x3 0
        ·linarith only[f35_1,f36_1,f39,h56,h58,h60]
        ·linarith only[bad,f10,f15,f19_1,f20,f26,f26_1,f28,f35,f38,f5,f9,h60]
     ·linarith only[f20_1,f26,f28,f36_1,f6,h56]
    ·obtain h61|h61:=lt_or_ge ρ 1
     ·obtain h62|h62:=lt_or_ge x5 1
      ·linarith only[f14,f20_1,f28,f39_1,f6,h61,h62]
      ·obtain h63|h63:=lt_or_ge H 3
       ·obtain h64|h64:=lt_or_ge x2 1
        ·linarith only[f11_1,f20,h64]
        ·linarith only[f11,f19_1,f28,f39,f6_1,h61,h62,h63,h64]
       ·obtain h65|h65:=lt_or_ge x1 1
        ·obtain h66|h66:=lt_or_ge x2 1
         ·linarith only[f11_1,f20,h66]
         ·linarith only[f11,f14,g2_1,h61,h65,h66]
        ·obtain h67|h67:=lt_or_ge x4 2
         ·linarith only[bad,f10,f111,f14,f15,f20_1,f27,f49,f9,g1,g5_1,h61,h63,h65,h67]
         ·obtain h68|h68:=lt_or_ge ρ 0
          ·linarith only[bad,f10,f14,f15,f19_1,f27,f28,f38,f49,f4_1,f6_1,f9,h68]
          ·obtain h69|h69:=lt_or_ge x2 2
           ·linarith only[bad,f10,f11_1,f15,f19_1,f27,f36,f37,f3_1,f4,f6_1,f9,h65,h67,h68,h69]
           ·linarith only[bad,f10,f11,f14,f16,f19_1,f27,f39,f49,f4_1,f6_1,f9,h62,h68,h69]
     ·obtain f104|f104|f104:=f104
      ·obtain ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
       ·linarith only[bad,f10,f14,f16,f19_1,f26,f26_1,f36,f49,f5,f6_1,f9,h56,h61]
       ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
        ·linarith only[f20,f48]
        ·linarith only[f20_1,f26,f28,f48,f6]
        ·linarith only[f20,f26,f48,h61]
        ·linarith only[f20_1,f26,f48,h61]
        ·linarith only[f19_1,f20,f26,f28,f48,f6]
        ·linarith only[f20,f20_1,f26,f28,f48,f6,h61]
        ·linarith only[bad,f10,f16,f19_1,f26,f27,f28,f48,f49,f4_1,f6_1,f9,h61]
        ·obtain h70|h70:=lt_or_ge x2 2
         ·linarith only[bad,f10,f11_1,f15,f20_1,f26,f27,f28,f37,f4_1,f6_1,f9,h56,h61,h70]
         ·linarith only[f104,f11,h70]
      ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
       ·linarith only[f104,f48]
       ·linarith only[f36,f48,h56]
       ·linarith only[f104,f14,f48,f7]
       ·linarith only[f104,f14,f20_1,f48,f7]
       ·linarith only[f104,f13,f19_1,f48,f6,f7]
       ·linarith only[f104,f13,f14,f20_1,f48,f6,f7]
       ·linarith only[bad,f10,f104,f14,f16,f19_1,f27,f48,f49,f4_1,f6_1,f9,h61]
       ·obtain h71|h71:=lt_or_ge x2 3
        ·linarith only[f104,f11_1,h71]
        ·obtain h72|h72:=lt_or_ge φ 7
         ·linarith only[bad,f10,f11,f14,f16,f19_1,f27,f49,f4_1,f5,f6_1,f9,h71,h72]
         ·linarith only[bad,f10,f11,f14,f16,f20_1,f27,f28,f4_1,f5,f9,h71,h72]
      ·linarith only[bad,f10,f104,f14,f19_1,f27,f28,f49,f4_1,f5,f6_1,f9,h61]
   ·obtain h73|h73:=lt_or_ge x4 1
    ·obtain ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
     ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
      ·linarith only[f20,f48]
      ·linarith only[f20_1,f28,f48,f6,f7]
      ·linarith only[f14,f20,f48,f7]
      ·linarith only[f14,f20,f20_1,f48,f7]
      ·linarith only[f19_1,f20,f28,f48,f6,f7]
      ·linarith only[f14,f20,f20_1,f28,f48,f6,f7]
      ·obtain h74|h74:=lt_or_ge x3 0
       ·linarith only[f35_1,f36_1,f48,h73,h74]
       ·linarith only[bad,f10,f15,f19_1,f20,f26,f26_1,f28,f35,f49,f5,f9,g5_1,h73,h74]
      ·obtain h75|h75:=lt_or_ge x5 0
       ·obtain h76|h76:=lt_or_ge x3 (-1)
        ·linarith only[bad,f10,f14,f16,f20_1,f26,f26_1,f28,f35_1,f49,f5,f9,g5_1,h73,h76]
        ·linarith only[f20_1,f28,f35,f48,f6,f7,h75,h76]
       ·obtain h77|h77:=lt_or_ge x3 0
        ·linarith only[f35_1,f36_1,f39,h73,h75,h77]
        ·linarith only[bad,f10,f15,f19_1,f20,f26,f26_1,f28,f35,f49,f5,f9,g5_1,h73,h77]
     ·linarith only[f20_1,f26,f28,f36_1,f6,h73]
    ·obtain h78|h78:=lt_or_ge ρ 1
     ·obtain h79|h79:=lt_or_ge x2 1
      ·linarith only[f11_1,f20,h79]
      ·obtain h80|h80:=lt_or_ge x1 1
       ·linarith only[f11,f14,g2_1,h78,h79,h80]
       ·obtain h81|h81:=lt_or_ge x4 2
        ·linarith only[bad,f10,f14,f15,f20_1,f27,f28,f3_1,f49,f6,f9,g5_1,h78,h80,h81]
        ·obtain h82|h82:=lt_or_ge ρ 0
         ·linarith only[bad,f10,f11,f14,f16,f20_1,f27,f28,f49,f4_1,f6_1,f9,h79,h82]
         ·linarith only[bad,f10,f14,f16,f20_1,f27,f28,f3_1,f49,f4_1,f6_1,f9,h80,h82]
     ·obtain f104|f104|f104:=f104
      ·obtain ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
       ·linarith only[bad,f10,f14,f16,f19_1,f26,f26_1,f36,f49,f5,f6_1,f9,h73,h78]
       ·linarith only[bad,f10,f104,f16,f20_1,f26,f27,f28,f49,f4_1,f6_1,f9,h78]
      ·linarith only[bad,f10,f104,f14,f16,f20_1,f27,f28,f49,f4_1,f5,f6_1,f9]
      ·linarith only[bad,f10,f104,f14,f20_1,f27,f28,f49,f4_1,f5,f6_1,f9,h78]
   ·obtain h83|h83:=lt_or_ge x4 1
    ·obtain ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
     ·linarith only[bad,f10,f14,f15,f16,f19_1,f26,f26_1,f28,f49,f5,f9]
     ·linarith only[f20_1,f26,f28,f36_1,f6,h83]
    ·obtain h84|h84:=lt_or_ge φ 8
     ·obtain h85|h85:=lt_or_ge x6 1
      ·linarith only[f14,f20_1,f36,f39_1,f42_1,f49,f7,h83,h84,h85]
      ·obtain h86|h86:=lt_or_ge ρ 1
       ·obtain h87|h87:=lt_or_ge x2 1
        ·linarith only[f11_1,f20,h87]
        ·obtain h88|h88:=lt_or_ge x1 1
         ·linarith only[f11,f14,g2_1,h86,h87,h88]
         ·linarith only[bad,f10,f11,f14,f16,f19_1,f27,f28,f3_1,f49,f4_1,f9,h87,h88]
       ·linarith only[bad,f10,f15,f19_1,f27,f36,f49,f4_1,f5,f6_1,f9,h83,h84,h86]
     ·obtain h89|h89:=lt_or_ge ρ 1
      ·obtain h90|h90:=lt_or_ge x1 1
       ·linarith only[bad,f10,f14,f15,f20_1,f27,f28,f4_1,f9,g2_1,h84,h89,h90]
       ·linarith only[bad,f10,f14,f15,f16,f20_1,f27,f28,f3_1,f4_1,f9,h84,h90]
      ·linarith only[bad,f10,f14,f16,f19_1,f27,f36,f49,f4_1,f5,f6_1,f9,h83,h89]
   ·obtain h91|h91:=lt_or_ge x4 1
    ·obtain ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
     ·obtain h92|h92:=lt_or_ge x5 0
      ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
       ·linarith only[f20,f48]
       ·linarith only[f20_1,f28,f48,f6,f7]
       ·linarith only[f14,f20,f48,f7]
       ·linarith only[f14,f20,f20_1,f48,f7]
       ·linarith only[f19_1,f20,f28,f48,f6,f7]
       ·linarith only[f14,f20,f20_1,f28,f48,f6,f7]
       ·linarith only[f39_1,f48,h92]
       ·linarith only[bad,f10,f14,f16,f20_1,f26_1,f28,f48,f49,f5,f6,f7,f9,h92]
      ·linarith only[bad,f10,f14,f15,f19_1,f26,f26_1,f28,f39,f49,f5,f9,g5_1,h91,h92]
     ·linarith only[f20_1,f26,f28,f36_1,f6,h91]
    ·obtain h93|h93:=lt_or_ge ρ 1
     ·obtain h94|h94:=lt_or_ge x2 1
      ·linarith only[f11_1,f20,h94]
      ·obtain h95|h95:=lt_or_ge x1 1
       ·linarith only[f11,f14,g2_1,h93,h94,h95]
       ·linarith only[bad,f10,f11,f14,f16,f19_1,f27,f28,f3_1,f49,f4_1,f9,h94,h95]
     ·linarith only[bad,f10,f14,f16,f19_1,f27,f28,f36,f49,f5,f6_1,f9,h91,h93]
   ·obtain h96|h96:=lt_or_ge x4 1
    ·obtain ⟨f26,f26_1⟩|⟨f26,f26_1,f26_2⟩:=f26
     ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
      ·linarith only[f20,f48]
      ·linarith only[f20_1,f28,f48,f6,f7]
      ·linarith only[f14,f20,f48,f7]
      ·linarith only[f14,f20,f20_1,f48,f7]
      ·linarith only[f19_1,f20,f28,f48,f6,f7]
      ·linarith only[f14,f20,f20_1,f28,f48,f6,f7]
      ·obtain h97|h97:=lt_or_ge x3 0
       ·linarith only[f35_1,f36_1,f48,h96,h97]
       ·linarith only[bad,f10,f15,f19_1,f20,f26,f26_1,f28,f35,f49,f5,f9,h97]
      ·obtain h98|h98:=lt_or_ge x5 0
       ·obtain h99|h99:=lt_or_ge x3 (-1)
        ·obtain f104|f104|f104:=f104
         ·linarith only[f104,f14,f20_1,f35_1,f7,h99]
         ·linarith only[bad,f10,f104,f14,f16,f19_1,f26,f26_1,f28,f49,f5,f9]
         ·linarith only[bad,f10,f104,f14,f20_1,f26,f26_1,f28,f35_1,f49,f5,f9,h99]
        ·linarith only[f20_1,f28,f35,f48,f6,f7,h98,h99]
       ·obtain h100|h100:=lt_or_ge x3 0
        ·linarith only[f35_1,f36_1,f39,h100,h96,h98]
        ·linarith only[bad,f10,f15,f19_1,f20,f26,f26_1,f28,f35,f49,f5,f9,h100]
     ·linarith only[f20_1,f26,f28,f36_1,f6,h96]
    ·obtain h101|h101:=lt_or_ge ρ 1
     ·obtain h102|h102:=lt_or_ge x2 1
      ·linarith only[f11_1,f20,h102]
      ·obtain h103|h103:=lt_or_ge x1 1
       ·linarith only[f11,f14,g2_1,h101,h102,h103]
       ·obtain h104|h104:=lt_or_ge x4 2
        ·linarith only[bad,f10,f14,f15,f20_1,f27,f28,f3_1,f49,f6,f9,g5_1,h101,h103,h104]
        ·obtain h105|h105:=lt_or_ge ρ 0
         ·linarith only[bad,f10,f11,f14,f16,f19_1,f27,f28,f49,f4_1,f9,h102,h105]
         ·linarith only[bad,f10,f14,f16,f19_1,f27,f28,f3_1,f49,f4_1,f9,h103,h105]
     ·obtain f104|f104|f104:=f104
      ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
       ·linarith only[f20,f48]
       ·linarith only[f36,f48,h96]
       ·linarith only[f20,f48,f7,h101]
       ·linarith only[f20_1,f48,f7,h101]
       ·linarith only[f19_1,f20,f36,f48,h96]
       ·linarith only[f20,f36,f48,f7,h101,h96]
       ·linarith only[bad,f10,f16,f19_1,f27,f28,f48,f49,f4_1,f5,f6_1,f9,h101]
       ·obtain h106|h106:=lt_or_ge x2 2
        ·linarith only[bad,f10,f11_1,f15,f19_1,f27,f28,f36,f49,f5,f6_1,f9,h101,h106,h96]
        ·linarith only[f104,f11,h106]
      ·obtain f48|f48|f48|f48|f48|f48|f48|f48:=f48
       ·linarith only[f104,f48]
       ·linarith only[f36,f48,h96]
       ·linarith only[f104,f14,f48,f7]
       ·linarith only[f104,f14,f20_1,f48,f7]
       ·linarith only[f104,f13,f19_1,f48,f6,f7]
       ·linarith only[f104,f13,f14,f20_1,f48,f6,f7]
       ·linarith only[bad,f10,f104,f16,f19_1,f27,f28,f48,f49,f4_1,f6_1,f9,h101]
       ·obtain h107|h107:=lt_or_ge x2 3
        ·linarith only[f104,f11_1,h107]
        ·linarith only[bad,f10,f11,f14,f16,f19_1,f27,f28,f49,f4_1,f5,f9,h107]
      ·linarith only[bad,f10,f104,f14,f19_1,f27,f28,f49,f4_1,f5,f9,h101]
theorem bpSj10k2 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  ≤  372223*((8*a+20*ρ-8*τ))+1022216*(H)+133334*(y)-1222216*(τ)+1566656*(ucQ76 2 τ)+200003*(φ)+5679*(i)+22467*(m)-1782685*((a%2))-728414*(if (1:ℤ) ≤ a then (1:ℤ) else 0)+0:=by
 have hL:=bpLj10k2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFj12 s dv info lev)
 linarith only[hL]
theorem bpLj10k3 (H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ:ℤ) (hh:bpHj13 H a i m t x0 x1 x2 x3 x4 xC y ρ τ φ) :
 0 ≤ 1022216*H+2977784*a+5679*i+22467*m-1782685*x0+1566656*xC+133334*y+7444460*ρ-4200000*τ+200003*φ-393693:=by
 obtain ⟨_,_,_,_,_,f9,f10,_,f13,f14,f15,f16,⟨f19,_⟩,_,_,f27,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨g1,_⟩,_,_,_,⟨_,g5_1⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1022216*H-2977784*a-5679*i-22467*m+1782685*x0-1566656*xC-133334*y-7444460*ρ+4200000*τ-200003*φ+393692 := by clear * - bad0;omega
 linarith only[bad,f10,f13,f14,f15,f16,f19,f27,f9,g1,g5_1]
theorem bpSj10k3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  ≤  372223*((8*a+20*ρ-8*τ))+1022216*(H)+133334*(y)-1222216*(τ)+1566656*(ucQ76 2 τ)+200003*(φ)+5679*(i)+22467*(m)-1782685*((a%2))-393693:=by
 have hL:=bpLj10k3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFj13 s dv info lev)
 linarith only[hL]
theorem bpLj10k4 (H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ:ℤ) (hh:bpHj14 H a i m t x0 x1 x2 x3 x4 x5 x6 x7 xC y ρ τ φ) :
 0 ≤ 1022216*H+2977784*a+5679*i+22467*m-1782685*x0+1566656*xC+133334*y+7444460*ρ-4200000*τ+200003*φ:=by
 obtain ⟨_,_,_,⟨f3,f3_1⟩,⟨f4,f4_1⟩,f5,⟨f6,f6_1⟩,f7,f8,f9,f10,⟨f11,f11_1⟩,⟨f12,f12_1⟩,f13,f14,f15,f16,⟨f19,f19_1⟩,f20,f22,_,_,_,_,⟨f33,f33_1⟩,⟨f34,f34_1⟩,f35,f36,⟨f37,f37_1⟩,_,_,_,_,f47,_,_,⟨f111,f111_1⟩,_,_,_,_,_,⟨gdv,_⟩,⟨gC,gC_1⟩,_,⟨g2,g2_1⟩,_,⟨g4,g4_1⟩,⟨g5,_⟩,_,_,⟨g8,_⟩⟩:=hh
 by_contra! bad0
 have bad : 0 ≤ -1022216*H-2977784*a-5679*i-22467*m+1782685*x0-1566656*xC-133334*y-7444460*ρ+4200000*τ-200003*φ-1 := by clear * - bad0;omega
 obtain f22|f22:=f22
 ·obtain f20|f20:=f20
  ·obtain h1|h1:=lt_or_ge x4 1
   ·obtain h2|h2:=lt_or_ge x5 0
    ·linarith only[f13,f19,f34_1,f6,f7,h2]
    ·linarith only[bad,f10,f13,f15,f19,f20,f22,f33_1,f35,f5,f6_1,f9,h1,h2]
   ·obtain h3|h3:=lt_or_ge x1 1
    ·linarith only[bad,f10,f13,f15,f19_1,f33,f36,f4_1,f8,f9,g2_1,h1,h3]
    ·obtain h4|h4:=lt_or_ge x5 1
     ·linarith only[bad,f10,f13,f15,f33,f34_1,f36,f3_1,f4,f6,f8,f9,h1,h3,h4]
     ·obtain h5|h5:=lt_or_ge x3 0
      ·obtain h6|h6:=lt_or_ge x4 2
       ·linarith only[bad,f10,f15,f20,f22,f33_1,f34,f35,f3_1,f4_1,f6_1,f9,h3,h4,h6]
       ·obtain h7|h7:=lt_or_ge x3 (-1)
        ·linarith only[bad,f10,f12_1,f13,f15,f19_1,f20,f22,f36,f4_1,f9,h7]
        ·obtain h8|h8:=lt_or_ge x6 4
         ·obtain h9|h9:=lt_or_ge a 5
          ·linarith only[bad,f10,f111_1,f13,f15,f19_1,f35,f3_1,f8,f9,g2_1,g5,h4,h6,h9]
          ·obtain h10|h10:=lt_or_ge ρ (-1)
           ·obtain h11|h11:=lt_or_ge a 6
            ·linarith only[f13,f22,f37_1,f6,f8,h10,h11,h8]
            ·linarith only[bad,f10,f13,f15,f19,f20,f36,f4_1,f9,g4,h11,h7]
           ·linarith only[bad,f10,f13,f15,f19,f20,f35,f4_1,f6_1,f9,h10,h4,h9]
         ·linarith only[bad,f10,f13,f15,f19_1,f20,f36,f37,f4_1,f6_1,f9,g4,h7,h8]
      ·linarith only[bad,f10,f12,f15,f19_1,f20,f34,f35,f3_1,f6_1,f9,g2,h3,h4,h5]
  ·obtain h12|h12:=lt_or_ge t 1
   ·obtain h13|h13:=lt_or_ge x5 0
    ·linarith only[f13,f19,f34_1,f6,f7,h13]
    ·obtain h14|h14:=lt_or_ge x3 1
     ·obtain h15|h15:=lt_or_ge x4 (-1)
      ·obtain h16|h16:=lt_or_ge xC 1
       ·linarith only[f16,f19,f22,f33_1,f7,h15,h16]
       ·obtain h17|h17:=lt_or_ge τ 3
        ·linarith only[f19,f22,f33_1,f7,h15,h17]
        ·linarith only[f12_1,f13,f19,f22,f6,h12,h14,h17]
      ·obtain h18|h18:=lt_or_ge ρ 1
       ·linarith only[bad,f10,f13,f14,f15,f19,f35,f5,f6,f9,h12,h13,h18]
       ·linarith only[bad,f10,f13,f15,f20,f33,f35,f5,f6,f9,h12,h13,h15,h18]
     ·obtain h19|h19:=lt_or_ge x2 3
      ·linarith only[bad,f10,f11_1,f12,f13,f16,f19,f35,f5,f7,f9,h12,h13,h14,h19]
      ·obtain h20|h20:=lt_or_ge ρ 3
       ·linarith only[f11,f13,f19,f22,f6,h12,h19,h20]
       ·obtain h21|h21:=lt_or_ge x3 2
        ·obtain h22|h22:=lt_or_ge xC 6
         ·linarith only[bad,f10,f13,f16,f19,f35,f5,f7,f9,h12,h13,h20,h22]
         ·linarith only[bad,f10,f13,f19,f22,f35,f5,f6,f9,g4_1,h12,h13,h21,h22]
        ·linarith only[bad,f10,f12,f13,f14,f16,f19,f35,f5,f6,f9,h12,h13,h21]
   ·obtain h23|h23:=lt_or_ge x1 1
    ·obtain h24|h24:=lt_or_ge ρ 1
     ·obtain h25|h25:=lt_or_ge x2 1
      ·obtain h26|h26:=lt_or_ge ρ 0
       ·linarith only[f20,f22,f8,g2_1,h23,h26]
       ·linarith only[bad,f10,f15,f20,f36,f5,f6_1,f7,f9,gdv,h12,h25,h26]
      ·linarith only[f11,f20,f22,g2_1,h23,h24,h25]
     ·obtain h27|h27:=lt_or_ge x3 1
      ·obtain h28|h28:=lt_or_ge x4 (-2)
       ·linarith only[f12_1,f19,f22,f33_1,g2_1,h23,h27,h28]
       ·obtain h29|h29:=lt_or_ge x2 2
        ·linarith only[bad,f10,f11_1,f15,f20,f36,f5,f6_1,f7,f9,h12,h24,h29]
        ·linarith only[f11,f12_1,f20,f33,g2_1,h23,h27,h28,h29]
      ·obtain h30|h30:=lt_or_ge x4 (-4)
       ·obtain h31|h31:=lt_or_ge xC 5
        ·linarith only[f16,f19,f22,f33_1,f7,h30,h31]
        ·obtain h32|h32:=lt_or_ge x2 4
         ·linarith only[f11_1,f19,f22,f33_1,f7,h30,h32]
         ·obtain h33|h33:=lt_or_ge x7 2
          ·linarith only[f11,f16,gC,h32,h33]
          ·obtain h34|h34:=lt_or_ge ρ 4
           ·linarith only[bad,f10,f20,f22,f3,f36,f4_1,f6_1,f9,gC_1,h12,h23,h33,h34]
           ·linarith only[bad,f10,f16,f20,f22,f36,f4_1,f6_1,f9,g2_1,h12,h23,h34]
       ·obtain h35|h35:=lt_or_ge xC 4
        ·linarith only[bad,f10,f12,f16,f20,f33,f36,f5,f6_1,f9,h12,h27,h30,h35]
        ·linarith only[bad,f10,f12,f20,f33,f36,f4_1,f6_1,f9,g2_1,h12,h23,h27,h30,h35]
    ·obtain h36|h36:=lt_or_ge t 2
     ·obtain h37|h37:=lt_or_ge ρ 1
      ·obtain h38|h38:=lt_or_ge x4 0
       ·linarith only[f13,f19,f22,f33_1,f6,h36,h37,h38]
       ·obtain h39|h39:=lt_or_ge x2 1
        ·linarith only[bad,f10,f111,f13,f15,f19,f22,f36,f3_1,f9,gdv,h23,h36,h39]
        ·linarith only[f11,f13,f33,f6,h36,h37,h38,h39]
      ·obtain h40|h40:=lt_or_ge x3 1
       ·obtain h41|h41:=lt_or_ge x7 1
        ·linarith only[bad,f10,f13,f16,f19,f36,f3_1,f4,f9,gC,h23,h37,h41]
        ·linarith only[bad,f10,f111,f12_1,f13,f19,f22,f36,f3_1,f9,gC_1,h23,h36,h40,h41]
       ·obtain h42|h42:=lt_or_ge x2 4
        ·linarith only[bad,f10,f11_1,f12,f13,f16,f19,f36,f3_1,f4,f9,h23,h40,h42]
        ·linarith only[bad,f10,f11,f111,f13,f16,f19,f22,f36,f3_1,f9,h23,h36,h42]
     ·obtain h43|h43:=lt_or_ge x1 2
      ·obtain h44|h44:=lt_or_ge x5 1
       ·linarith only[f34_1,h36,h44]
       ·obtain h45|h45:=lt_or_ge x4 0
        ·obtain h46|h46:=lt_or_ge x6 0
         ·obtain h47|h47:=lt_or_ge x4 (-1)
          ·obtain h48|h48:=lt_or_ge x6 (-1)
           ·obtain h49|h49:=lt_or_ge x4 (-2)
            ·obtain h50|h50:=lt_or_ge x6 (-2)
             ·obtain h51|h51:=lt_or_ge x4 (-3)
              ·obtain h52|h52:=lt_or_ge x6 (-3)
               ·obtain h53|h53:=lt_or_ge x4 (-4)
                ·obtain h54|h54:=lt_or_ge x6 (-4)
                 ·linarith only[bad,f10,f16,f20,f22,f34,f35,f37_1,f3_1,f6_1,f9,g2_1,h43,h44,h54]
                 ·obtain h55|h55:=lt_or_ge xC 6
                  ·linarith only[f16,f19,f22,f33_1,g2,h23,h53,h55]
                  ·linarith only[bad,f10,f20,f22,f33_1,f35,f37,f3_1,f6_1,f9,g2_1,h43,h44,h53,h54,h55]
                ·linarith only[f33,f37_1,h36,h52,h53]
               ·obtain h56|h56:=lt_or_ge ρ 2
                ·linarith only[f19,f22,f33_1,g2_1,h43,h51,h56]
                ·linarith only[bad,f10,f16,f20,f33_1,f35,f37,f3_1,f6_1,f9,g2_1,h23,h44,h51,h52,h56]
              ·linarith only[f33,f37_1,h36,h50,h51]
             ·obtain h57|h57:=lt_or_ge x2 3
              ·linarith only[f11_1,f19,f22,f33_1,g2,h23,h49,h57]
              ·linarith only[bad,f10,f11,f16,f20,f22,f36,f37,f3_1,f6_1,f9,g2_1,h43,h50,h57]
            ·linarith only[f33,f37_1,h36,h48,h49]
           ·obtain h58|h58:=lt_or_ge x7 1
            ·linarith only[f16,f19,f22,f33_1,g2,gC,h23,h47,h58]
            ·linarith only[bad,f10,f20,f22,f35,f37,f3_1,f6_1,f9,g2_1,g8,gC_1,h43,h44,h48,h58]
          ·linarith only[f33,f37_1,h36,h46,h47]
         ·obtain h59|h59:=lt_or_ge xC 1
          ·linarith only[f16,f19,f22,f33_1,g2,h23,h45,h59]
          ·obtain h60|h60:=lt_or_ge τ 3
           ·linarith only[f19,f22,f33_1,g2,h23,h45,h60]
           ·obtain h61|h61:=lt_or_ge x2 2
            ·linarith only[f11_1,h60,h61]
            ·linarith only[bad,f10,f11,f16,f20,f22,f36,f37,f3_1,f6_1,f9,g2_1,h43,h46,h61]
        ·obtain h62|h62:=lt_or_ge x6 1
         ·linarith only[f33,f37_1,h36,h45,h62]
         ·obtain h63|h63:=lt_or_ge ρ 0
          ·linarith only[bad,f10,f15,f20,f22,f34,f35,f3_1,f6_1,f9,g2_1,h43,h44,h63]
          ·linarith only[bad,f10,f15,f20,f33,f35,f37,f3_1,f6_1,f9,g2_1,h43,h44,h45,h62,h63]
      ·obtain h64|h64:=lt_or_ge t 3
       ·obtain h65|h65:=lt_or_ge x5 1
        ·linarith only[f34_1,h36,h65]
        ·obtain h66|h66:=lt_or_ge ρ 0
         ·linarith only[bad,f10,f111,f13,f15,f19,f22,f35,f3_1,f9,h43,h64,h65,h66]
         ·obtain h67|h67:=lt_or_ge x4 (-1)
          ·obtain h68|h68:=lt_or_ge x7 1
           ·linarith only[f16,f19,f22,f33_1,g2,gC,h43,h67,h68]
           ·linarith only[bad,f10,f111,f13,f16,f19,f22,f35,f3_1,f9,gC_1,h43,h64,h65,h68]
          ·linarith only[bad,f10,f111,f13,f16,f20,f33,f35,f3_1,f9,h43,h64,h65,h66,h67]
       ·obtain h69|h69:=lt_or_ge x1 3
        ·obtain h70|h70:=lt_or_ge x3 0
         ·obtain h71|h71:=lt_or_ge x6 2
          ·linarith only[f12_1,f19,f22,f37_1,g2_1,h64,h69,h70,h71]
          ·obtain h72|h72:=lt_or_ge x4 1
           ·linarith only[f12_1,f19,f22,f33_1,g2_1,h69,h70,h72]
           ·obtain h73|h73:=lt_or_ge ρ (-1)
            ·linarith only[f20,f22,f8,g2_1,h69,h73]
            ·linarith only[bad,f10,f15,f20,f33,f36,f3_1,f6_1,f9,g2_1,h64,h69,h72,h73]
         ·obtain h74|h74:=lt_or_ge x7 1
          ·linarith only[bad,f10,f12,f16,f20,f36,f3_1,f6_1,f9,g2,gC,h43,h64,h70,h74]
          ·obtain h75|h75:=lt_or_ge ρ 1
           ·linarith only[bad,f10,f20,f22,f36,f3_1,f6_1,f9,g2_1,gC_1,h64,h69,h74,h75]
           ·linarith only[bad,f10,f16,f20,f22,f36,f3_1,f6_1,f9,g2_1,h64,h69,h75]
        ·obtain h76|h76:=lt_or_ge t 4
         ·obtain h77|h77:=lt_or_ge x3 0
          ·obtain h78|h78:=lt_or_ge x4 1
           ·obtain h79|h79:=lt_or_ge x6 2
            ·obtain h80|h80:=lt_or_ge xC 1
             ·linarith only[f16,f19,f22,f33_1,g2,h69,h78,h80]
             ·linarith only[bad,f10,f111,f12_1,f13,f19,f22,f36,f3_1,f9,h69,h76,h77,h80]
            ·linarith only[f33_1,f37,h76,h78,h79]
           ·linarith only[bad,f10,f111,f13,f15,f19,f22,f33,f36,f3_1,f9,h69,h76,h78]
          ·linarith only[bad,f10,f111,f12,f13,f16,f19,f22,f36,f3_1,f9,h69,h76,h77]
         ·obtain h81|h81:=lt_or_ge x1 4
          ·obtain h82|h82:=lt_or_ge x5 2
           ·linarith only[f34_1,h76,h82]
           ·obtain h83|h83:=lt_or_ge ρ (-1)
            ·linarith only[bad,f10,f15,f20,f22,f34,f35,f3_1,f6_1,f9,g2_1,h81,h82,h83]
            ·obtain h84|h84:=lt_or_ge x3 0
             ·obtain h85|h85:=lt_or_ge x7 1
              ·linarith only[bad,f10,f16,f20,f34,f35,f3_1,f6_1,f9,g2,gC,h69,h82,h83,h85]
              ·linarith only[f12_1,f20,f22,g2_1,g8,h81,h84,h85]
             ·linarith only[bad,f10,f12,f16,f20,f22,f34,f35,f3_1,f6_1,f9,g2_1,h81,h82,h84]
          ·obtain h86|h86:=lt_or_ge t 5
           ·linarith only[bad,f10,f111,f13,f15,f16,f19,f22,f36,f3_1,f9,h81,h86]
           ·obtain h87|h87:=lt_or_ge x1 5
            ·obtain h88|h88:=lt_or_ge ρ (-2)
             ·linarith only[bad,f10,f15,f20,f22,f36,f3_1,f6_1,f9,g2_1,h86,h87,h88]
             ·linarith only[bad,f10,f16,f20,f22,f36,f3_1,f6_1,f9,g2_1,h86,h87,h88]
            ·obtain h89|h89:=lt_or_ge t 6
             ·linarith only[bad,f10,f111,f13,f15,f16,f19,f22,f36,f3_1,f9,h87,h89]
             ·linarith only[bad,f10,f13,f15,f16,f20,f22,f36,f4_1,f6_1,f9,h89]
 ·obtain h90|h90:=lt_or_ge ρ 1
  ·obtain h91|h91:=lt_or_ge x1 1
   ·obtain h92|h92:=lt_or_ge x2 1
    ·obtain h93|h93:=lt_or_ge ρ 0
     ·linarith only[f14,f8,g2_1,h91,h93]
     ·obtain h94|h94:=lt_or_ge x5 0
      ·linarith only[f13,f19,f34_1,f6,f7,h94]
      ·linarith only[bad,f10,f13,f15,f19,f35,f5,f6_1,f7,f9,gdv,h92,h93,h94]
    ·linarith only[f11,f14,g2_1,h90,h91,h92]
   ·obtain h95|h95:=lt_or_ge ρ 0
    ·linarith only[bad,f10,f14,f15,f16,f19,f22,f36,f4_1,f9,h95]
    ·obtain h96|h96:=lt_or_ge x2 2
     ·obtain h97|h97:=lt_or_ge x5 1
      ·linarith only[bad,f10,f15,f19,f22,f34_1,f36,f3_1,f4,f6,f9,h90,h91,h97]
      ·obtain h98|h98:=lt_or_ge x6 0
       ·linarith only[f14,f19,f22,f37_1,f6,h90,h98]
       ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
        ·linarith only[bad,f10,f15,f19_1,f34,f35,f3_1,f4,f47,f6_1,f9,h91,h95,h97]
        ·linarith only[f34,f47,h97]
        ·linarith only[f47,f8,g2,h91,h95]
        ·linarith only[f19,f47,g2,h91,h95]
        ·linarith only[f19_1,f34,f47,f8,h97]
        ·linarith only[f34,f47,f8,g2,h91,h95,h97]
        ·obtain f20|f20:=f20
         ·linarith only[bad,f10,f15,f19_1,f20,f34,f35,f3_1,f4,f6_1,f9,h91,h95,h97]
         ·linarith only[bad,f10,f13,f15,f20,f34,f35,f47,f4_1,f6_1,f9,h95,h97]
        ·obtain f20|f20:=f20
         ·linarith only[bad,f10,f15,f19_1,f20,f34,f35,f3_1,f4,f6_1,f9,h91,h95,h97]
         ·linarith only[bad,f10,f11_1,f15,f20,f34,f37,f3_1,f47,f6_1,f9,h91,h95,h96,h97,h98]
        ·linarith only[bad,f10,f11_1,f15,f22,f37,f3_1,f4,f47,f6_1,f9,h91,h95,h96,h98]
        ·linarith only[bad,f10,f11_1,f15,f19_1,f22,f3_1,f47,f4_1,f9,h91,h95,h96]
        ·linarith only[bad,f10,f11_1,f15,f19_1,f22,f3_1,f4,f47,f9,h91,h95,h96]
        ·obtain f20|f20:=f20
         ·linarith only[bad,f10,f15,f19_1,f20,f34,f35,f3_1,f4,f6_1,f9,h91,h95,h97]
         ·obtain h99|h99:=lt_or_ge x4 0
          ·linarith only[bad,f10,f11_1,f15,f20,f22,f33_1,f3_1,f47,f9,h91,h95,h96,h99]
          ·linarith only[bad,f10,f13,f15,f20,f33,f34,f47,f4_1,f6_1,f9,h95,h97,h99]
     ·linarith only[bad,f10,f11,f14,f16,f19,f22,f36,f4_1,f9,h90,h96]
  ·obtain h100|h100:=lt_or_ge x3 1
   ·obtain h101|h101:=lt_or_ge x4 (-2)
    ·obtain h102|h102:=lt_or_ge x1 1
     ·linarith only[f12_1,f14,f19,f33_1,g2_1,h100,h101,h102]
     ·obtain h103|h103:=lt_or_ge x4 (-3)
      ·linarith only[bad,f10,f12_1,f14,f16,f19,f22,f33_1,f36,f4_1,f9,h100,h103]
      ·obtain f20|f20:=f20
       ·linarith only[f19,f20,f33_1,f7,h101,h90]
       ·linarith only[bad,f10,f16,f20,f22,f33,f36,f3_1,f4_1,f9,h102,h103,h90]
    ·obtain f20|f20:=f20
     ·linarith only[bad,f10,f13,f15,f19,f20,f36,f5,f7,f9,h90]
     ·obtain h104|h104:=lt_or_ge x2 2
      ·obtain h105|h105:=lt_or_ge x4 (-1)
       ·linarith only[f11_1,f19,f33_1,f7,h104,h105,h90]
       ·linarith only[bad,f10,f11_1,f13,f15,f20,f33,f36,f5,f9,h104,h105,h90]
      ·linarith only[bad,f10,f11,f13,f16,f20,f33,f36,f4_1,f9,h101,h104,h90]
   ·obtain h106|h106:=lt_or_ge x4 (-4)
    ·obtain h107|h107:=lt_or_ge xC 5
     ·linarith only[f14,f16,f19,f33_1,f7,h106,h107]
     ·obtain h108|h108:=lt_or_ge x2 4
      ·linarith only[f11_1,f14,f19,f33_1,f7,h106,h108]
      ·obtain h109|h109:=lt_or_ge x7 2
       ·linarith only[f11,f16,gC,h108,h109]
       ·obtain h110|h110:=lt_or_ge ρ 4
        ·linarith only[bad,f10,f14,f16,f19,f22,f36,f4_1,f9,gC_1,h109,h110]
        ·obtain h111|h111:=lt_or_ge x2 6
         ·linarith only[bad,f10,f11_1,f13,f19,f36,f4,f5,f9,gC_1,h109,h110,h111]
         ·linarith only[bad,f10,f11,f14,f16,f19,f22,f36,f4_1,f5,f9,h111]
    ·obtain f20|f20:=f20
     ·linarith only[bad,f10,f12,f13,f15,f19,f20,f36,f5,f7,f9,h100]
     ·obtain h112|h112:=lt_or_ge xC 4
      ·obtain h113|h113:=lt_or_ge x2 3
       ·linarith only[bad,f10,f11_1,f12,f13,f16,f19,f36,f5,f7,f9,h100,h113]
       ·linarith only[f11,f16,h112,h113]
      ·obtain h114|h114:=lt_or_ge t 1
       ·obtain h115|h115:=lt_or_ge x2 3
        ·linarith only[bad,f10,f12,f13,f19,f36,f5,f7,f9,gdv,h100,h112,h115]
        ·linarith only[bad,f10,f11,f13,f16,f20,f33,f36,f5,f6,f9,h106,h114,h115]
       ·obtain h116|h116:=lt_or_ge x1 1
        ·linarith only[bad,f10,f12,f20,f33,f36,f4_1,f6_1,f9,g2_1,h100,h106,h112,h114,h116]
        ·linarith only[bad,f10,f12,f16,f20,f22,f33,f36,f3_1,f4_1,f9,h100,h106,h116]
theorem bpSj10k4 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:EarlyInfo68 j a ρ τ y t φ) (lev:j=1) :
 0  ≤  372223*((8*a+20*ρ-8*τ))+1022216*(H)+133334*(y)-1222216*(τ)+1566656*(ucQ76 2 τ)+200003*(φ)+5679*(i)+22467*(m)-1782685*((a%2))+0:=by
 have hL:=bpLj10k4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bpFj14 s dv info lev)
 linarith only[hL]
theorem bpCj10 {j:ℕ} (lev:j=1) :
 uAC676 ⟨372223,1022216,0,133334,-1222216,1566656,200003⟩ bpRj10 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=bpSj10k0 s div info lev
  norm_num [bpRj10,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSj10k1 s div info lev
  norm_num [bpRj10,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSj10k2 s div info lev
  by_cases ap : (1:ℤ) ≤ a <;> norm_num [bpRj10,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢ <;> linarith only[v]
 ·have v:=bpSj10k3 s div info lev
  norm_num [bpRj10,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=bpSj10k4 s div info lev
  norm_num [bpRj10,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
theorem bpEj10 {W A R H Y₀ S U C B n0 n1 v den E i m:ℤ}
 (b:Bounds W A R H Y₀ S U C B) (uc:4*U≤W+n0+n1)
 (paid:bpRj10.total
  ((⟨372223,1022216,0,133334,-1222216,1566656,200003⟩:Mix).eval
   (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m):
  boostedPaid76 bpRj10
   4200003 0 W n0 n1 v den E i m:=by
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold boostedPaid76
 simp only[bpRj10,Rate.total, Mix.eval] at paid ⊢
 norm_num
 rcases ha with ha|ha <;> linarith only[hm,hu,hy,he,hc,hn,hb,ha,paid,uc]
-- BPROWS77 }
end ProximityPrize.SubmissionBinaryLower.ufn.J60
