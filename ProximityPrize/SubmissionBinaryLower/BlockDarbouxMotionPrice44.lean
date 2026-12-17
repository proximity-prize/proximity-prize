import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMotionLayout51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxSharpCC51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxOrdersValue51
set_option autoImplicit false
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
namespace Move51
local notation "V("y")" => eval₂RingHom φ y

theorem remShift (r s U:K[X]) (rn:r≠0) (rs:IsCoprime r s):
    ∃μ:K[X],μ.natDegree≤ r.natDegree∧r∣U+μ*s:=by
  obtain ⟨a,b,e⟩:=rs
  refine ⟨(b*U)%r,?_,?_⟩
  · exact natDegree_le_natDegree (degree_mod_lt _ rn).le
  · refine ⟨a*U+s*((b*U)/r),?_⟩
    linear_combination -U*e+s*(EuclideanDomain.mod_add_div (b*U) r) -
      (r*s*((b*U)/r))*CharTwo.two_eq_zero (R:=K[X])+(b*U*s)*CharTwo.two_eq_zero (R:=K[X])

theorem e_deg (a b H:K[X]):
    (rP a b H).natDegree≤H.natDegree+b.natDegree+a.natDegree:=by
  have v:=natDegree_mul_le (p:=Polynomial.X) (q:=H)
  rw [natDegree_X] at v
  have m:=natDegree_mul_le (p:=Polynomial.X*H) (q:=b)
  have w:=natDegree_mul_le (p:=Polynomial.X*H*b) (q:=a)
  exact (natDegree_derivative_le _).trans (by omega)

theorem g_deg (a b H:K[X]):
    (wP a b H).natDegree≤2*b.natDegree+2*H.natDegree+(rP a b H).natDegree-2:=by
  have v:=natDegree_mul_le (p:=b^2) (q:=H^2)
  rw [natDegree_pow,natDegree_pow] at v
  have m:=natDegree_mul_le (p:=b^2*H^2) (q:=rP a b H)
  exact (natDegree_hasseDeriv_le _ 2).trans (by omega)

variable {h f:BiPoly K} (p:Plane51 h f)

include N p in
theorem travel (a b r μ H:K[X]) (y:E) (dy:V(y) f=V(y) h*d.d1 y)
    (yn:φ a=φ b*y) (hh:φ r^4*φ H=φ b^4*V(y) h)
    (rn:r≠0) (dvd:r∣a+μ*b) (D ws H₀:ℕ) (bd:b.natDegree≤ D)
    (ad:a.natDegree≤ ws) (cost:a.natDegree+D≤ ws+r.natDegree)
    (md:μ.natDegree+2*D≤ ws+r.natDegree) (hd:H.natDegree≤ H₀):
    Nonempty (Travel51 d h f r μ b y D ws (ws+H₀) (ws+3*H₀-2)):=by
  obtain ⟨c,eq⟩:=dvd
  have er:=e_deg a b H
  have wg:=g_deg a b H
  refine ⟨⟨c,rP a b H,wP a b H,bd,?_,by omega,by omega,?_,
    clear_r N p a b r H y dy yn hh,clear_w N p a b r H y dy yn hh⟩⟩
  · by_cases cn:c=0
    · simp [cn]
    have k:=natDegree_add_le a (μ*b)
    have m:=natDegree_mul_le (p:=μ) (q:=b)
    rw [eq,natDegree_mul rn cn] at k
    omega
  · rw [←map_mul,←eq,map_add,map_mul,yn];ring

end Move51
end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Move51
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
noncomputable section

/-- Sufficient inequalities for a common coefficient layout in the folded branch. -/
structure Funds44 (t b z ix:ℕ):Prop where
  tlo:295000≤t
  thi:t≤303000
  blo:b≤1300
  zlo:z≤500
  ilo:ix≤500
  gain:660144287+18984*b+49309*z+21385*ix+800000≤2281*t

def LayoutOffer44 (t b z ix S T:ℕ) (charge:Layout→ℕ):Prop:=
  ∃ (q:Layout) (k jp:ℕ),
    q.ws=1048575+b+2*z+ix∧q.D=b+z ∧
    q.R=q.ws+(4*1048575+t+4*z)∧q.W=q.ws+3*(4*1048575+t+4*z)-2 ∧
    q.M=65∧q.ceiling=124∧q.i=82∧q.l=96 ∧
    0< k∧0< jp∧2*q.L+12*q.D<2*S ∧
    2*q.L+12*q.D<2*(k+(S-T))+q.W+3*q.D ∧
    2*q.L+12*q.D<2*(jp+(S-2*T))+2*(q.W+3*q.D) ∧
    (q.l+1)*k+(q.i+1)*jp+charge q< q.count


def PoleOffer44 (t b z ix S T c:ℕ):Prop:=
  LayoutOffer44 t b z ix (S+65*z) T (fun q=>c+q.poleBudget 65*z)

structure LayoutRange44 (t b z ix:ℕ):Prop where
  tlo:285000≤t
  thi:t≤309126
  blo:b≤2000
  zlo:z≤2000
  ilo:ix≤1000

structure PoleFunds44 (t b z ix:ℕ) : Prop extends LayoutRange44 t b z ix where
  joint:b+z≤1800

def poleDebit44 (b z ix:ℕ):=661491969+18984*b+49309*z+21385*ix

def poleGain44 (t z:ℕ):=2281*t+22272*z

def foldBill44 (t b:ℕ):=10888410304+1080*t-2400*b

def reserve44 (t b z ix:ℕ):=(2281*t-(660144287+18984*b+49309*z+21385*ix+2))/2

namespace Funds44

variable {t b z ix S T c₀ c₁ E:ℕ}

private def nn (j:Fin 4) (k:Fin 2):ℕ:=62-7*j.val-3*k.val
private def ws (b z ix:ℕ):=1048575+b+2*z+ix
private def W (t b z ix:ℕ):=13631473+b+14*z+ix+3*t
private def R (t b z ix:ℕ):=ws b z ix+(4*1048575+t+4*z)
private def pp (t b z ix S:ℕ) (j:Fin 4) (k:Fin 2):ℕ:=
  (2*S-2+(13*j.val+5*k.val)*(b+z)-
    (2*65*(b+z)+j.val*W t b z ix+k.val*R t b z ix))/2

private theorem fit (f:LayoutRange44 t b z ix) (s:65071644+8*t≤ S+8*242403+121600)
    (j:Fin 4) (k:Fin 2):nn j k*(ws b z ix-2*(b+z))≤ pp t b z ix S j k:=by
  rcases f with ⟨ta,tb,bb,zz,ii⟩
  fin_cases j <;> fin_cases k <;> norm_num [nn,pp,W,R,ws] <;> ring_nf <;> omega

private theorem pay (f:LayoutRange44 t b z ix) (s:65071644+8*t≤ S+8*242403+121600)
    (j:Fin 4) (k:Fin 2):
    2*pp t b z ix S j k+2*65*(b+z)+j.val*W t b z ix+k.val*R t b z ix ≤
    2*(S-1-6*(b+z))+12*(b+z)+(13*j.val+5*k.val)*(b+z):=by
  rcases f with ⟨ta,tb,bb,zz,ii⟩
  fin_cases j <;> fin_cases k <;> norm_num [pp,W,R,ws] <;> ring_nf <;> omega

private def lay (f:LayoutRange44 t b z ix) (s:65071644+8*t≤ S+8*242403+121600):Layout where
  D:=b+z
  ws:=ws b z ix
  R:=R t b z ix
  W:=W t b z ix
  M:=65
  L:=S-1-6*(b+z)
  n:=nn
  P:=pp t b z ix S
  wide:=by have:=f.blo;unfold ws;omega
  room:=by rcases f with ⟨ta,tb,bb,zz,ii⟩;unfold W;omega
  den:=by intro j k;fin_cases j <;> fin_cases k <;> decide
  fit:=fit f s
  pay:=pay f s

private theorem dim (f:LayoutRange44 t b z ix) (s:65071644+8*t≤ S+8*242403+121600):
    (lay f s).ceiling=124∧(lay f s).i=82∧(lay f s).l=96:=by
  exact ⟨rfl,rfl,rfl⟩

private def fee (t b z ix:ℕ):=30349954124+24836*b+53780*z+1824*t+21648*ix

private def cell (q:Layout) (j:Fin 4) (k:Fin 2):ℕ:=
  (q.n j k+1)*(q.P j k+1)-((q.n j k+1)*q.n j k/2)*(q.ws-2*q.D)

private theorem flatCount (q:Layout):
    q.count=cell q 0 0+cell q 0 1+cell q 1 0+cell q 1 1+cell q 2 0+cell q 2 1+cell q 3 0+cell q 3 1:=by
  simp [Layout.count,cell,Fin.sum_univ_succ,add_assoc]

private theorem cents (N U S V C:ℕ):
    2*(N+1)*S+(N+1)*V≤2*((N+1)*((2*S-2+V-C)/2+1)-((N+1)*N/2)*U)
        + (N+1)*(1+C)+2*((N+1)*N/2)*U:=by
  have p:2*S+V≤2*((2*S-2+V-C)/2)+C+3:=by omega
  have y:=Nat.mul_le_mul_left (N+1) p
  have z:=(show ∀ x y:ℕ,x≤ x-y+y from by omega) ((N+1)*((2*S-2+V-C)/2+1)) (((N+1)*N/2)*U)
  linarith only [y,z]

private theorem cells (f:LayoutRange44 t b z ix) (s:65071644+8*t≤ S+8*242403+121600):
    816*S≤2*(lay f s).count+fee t b z ix:=by
  have each (j:Fin 4) (k:Fin 2):2*(nn j k+1)*S+(nn j k+1)*((13*j.val+5*k.val)*(b+z))
      ≤2*cell (lay f s) j k+(nn j k+1)*(1+(2*65*(b+z)+j.val*W t b z ix+k.val*R t b z ix))
        +2*((nn j k+1)*nn j k/2)*(ws b z ix-2*(b+z)):=by
    exact cents (nn j k) (ws b z ix-2*(b+z)) S ((13*j.val+5*k.val)*(b+z))
      (2*65*(b+z)+j.val*W t b z ix+k.val*R t b z ix)
  have bu:(ws b z ix-2*(b+z))+b=1048575+ix:=by have:=f.blo;unfold ws;omega
  have a00:=each 0 0
  have a01:=each 0 1
  have a10:=each 1 0
  have a11:=each 1 1
  have a20:=each 2 0
  have a21:=each 2 1
  have a30:=each 3 0
  have a31:=each 3 1
  norm_num [nn,W,R,ws] at bu a00 a01 a10 a11 a20 a21 a30 a31
  rw [flatCount]
  unfold fee
  linarith only [bu,a00,a01,a10,a11,a20,a21,a30,a31]

private def amt (t b z ix T:ℕ):=2*T-(W t b z ix+3*(b+z))
private theorem positive (f:LayoutRange44 t b z ix) (tr:7394505+2*t≤ T+484806+120000):
    2≤ amt t b z ix T:=by
  rcases f with ⟨ta,tb,bb,zz,ii⟩
  unfold amt W
  omega

private theorem offer (c:Layout→ℕ) (f:LayoutRange44 t b z ix)
    (s:65071644+8*t≤ S+8*242403+121600)
    (tr:7394505+2*t≤ T+484806+120000)
    (room:2*c (lay f s)+263*amt t b z ix T+fee t b z ix<816*S):LayoutOffer44 t b z ix S T c:=by
  obtain ⟨ht,hi,hl⟩:=dim f s
  have hk:=positive f tr
  refine ⟨lay f s,amt t b z ix T/2,amt t b z ix T,rfl,rfl,rfl,?_,rfl,ht,hi,hl,
    by omega,by omega, ?_, ?_, ?_, ?_⟩
  · change W t b z ix=ws b z ix+3*(4*1048575+t+4*z)-2
    unfold W ws
    omega
  · change 2*(S-1-6*(b+z))+12*(b+z)<2*S
    have:=f.blo
    have:=f.zlo
    have:=f.tlo
    omega
  · dsimp only [lay,amt]
    have:=f.blo
    have:=f.zlo
    have:=f.tlo
    omega
  · dsimp only [lay,amt]
    have:=f.blo
    have:=f.zlo
    have:=f.tlo
    omega
  · rw [hl,hi]
    have:=cells f s
    omega


private theorem poleCharge (f:LayoutRange44 t b z ix)
    (s:65071644+8*t≤ S+8*242403+121600): (lay f s).poleBudget 65=15384:=by
  have row (j:Fin 4) (k:Fin 2):
      (∑ l:Fin ((lay f s).n j k+1),(lay f s).poleOrder 65 j k l.val)=
      (nn j k+1)*nn j k/2+(nn j k+1)*(3*k.val+8*j.val):=by
    change (∑ l:Fin (nn j k+1),(65-(65-l.val-3*k.val-8*j.val)))=_
    have e (l:Fin (nn j k+1)):65-(65-l.val-3*k.val-8*j.val)=l.val+(3*k.val+8*j.val):=by
      have hl:=l.isLt
      unfold nn at hl
      omega
    simp_rw [e]
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        smul_eq_mul,Fin.sum_univ_eq_sum_range (fun i:ℕ=>i),Finset.sum_range_id]
    simp [Nat.mul_comm]
  unfold Layout.poleBudget
  simp_rw [row]
  decide

/-- Two finite/infinite plans with a common factor at all denominator poles. -/
theorem poleOffers (f:LayoutRange44 t b z ix)
    (e:E+3*1478821=4*1048575+t)
    {Debt gapB:ℕ} (s:S+Debt=44*1478821+8*E+17*gapB) (sd:Debt≤40000) (tr:5*1478821+2*E+Debt≤T+120000)
    (cost:2*(145*c₀+263*c₁+408*408*Debt)+408*poleDebit44 b z ix≤
       408*(2*foldBill44 t b+poleGain44 t z+13872*gapB)):
    PoleOffer44 t b z ix S T c₀∨PoleOffer44 t b z ix (S+T-(5*1478821+2*E)) T c₁:=by
  have ht:7394505+2*t≤T+484806+120000:=by omega
  by_cases h:2*(c₀+15384*z)+263*amt t b z ix T+fee t b z ix<816*(S+65*z)
  · refine Or.inl (offer (fun q=>c₀+q.poleBudget 65*z) f (by omega) ht ?_)
    simpa only [poleCharge] using h
  refine Or.inr (offer (fun q=>c₁+q.poleBudget 65*z) f (by omega) ht ?_)
  rw [poleCharge]
  have:=positive f ht
  rcases f with ⟨ta,tb,bb,zz,ii⟩
  unfold foldBill44 poleDebit44 poleGain44 at cost
  unfold amt W at this
  unfold fee amt W at h ⊢
  omega

end Funds44
end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Move51

#print axioms ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Move51.Funds44.poleOffers
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K:Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d:Hasse (FractionRing K[X])}
variable (N:Native (F:=K) d)

open Jet51
variable {h f A B g Γ R:BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

open Block
variable {s:Finset (FractionRing K[X])} {n m k j i l:ℕ}

theorem Recovered.clean (z:Recovered d h f B g n s):
   ∃T:Finset E,T⊆s∧s.card≤ T.card+n+g.natDegree ∧
     ∀y∈T,V(y) g≠0∧V(y) B=(V(y) g)^2*(V(y) h)^3*d.d2 y:=by
   obtain ⟨c,cn,cd,e⟩:=z.track
   let T:=s.filter (fun y=>V(y) (c*g)≠0)
   have b:(s\T).card≤(c*g).natDegree:=by
     by_contra! n
     apply mul_ne_zero cn z.jet.gn
     apply sep n
     intro y hy
     obtain ⟨hy,ne⟩:=Finset.mem_sdiff.mp hy
     exact Classical.byContradiction fun k=>ne (Finset.mem_filter.mpr ⟨hy,k⟩)
   have ts:T⊆s:=Finset.filter_subset _ _
   refine ⟨T,ts,?_,?_⟩
   · have a:=natDegree_mul_le (p:=c) (q:=g)
     have m:=Finset.card_sdiff_add_card_eq_card ts
     omega
   intro y hy
   obtain ⟨hy,p⟩:=Finset.mem_filter.mp hy
   rw [map_mul] at p
   refine ⟨right_ne_zero_of_mul p,?_⟩
   apply mul_left_cancel₀ (left_ne_zero_of_mul p)
   rw [e y hy,Sections51.Z]
   ring

theorem labels {α β:Type} [DecidableEq α] [DecidableEq β] {U:Finset α} {T:Finset β} {v:α→β}
    (i:Set.InjOn v ↑U) (s:T⊆U.image v):
    ∃pool:Finset α,pool⊆U∧T.card=pool.card∧(∀y∈pool,v y∈T):=by
   let pool:=U.filter (fun y=>v y∈T)
   have y:pool⊆U:=Finset.filter_subset _ _
   have e:T=pool.image v:=by
     ext t
     constructor
     · intro ht
       obtain ⟨a,ha,e⟩:=Finset.mem_image.mp (s ht)
       exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,e.symm ▸ ht⟩,e⟩
     intro ht
     obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp ht
     exact (Finset.mem_filter.mp ha).2
   exact ⟨pool,y,(congrArg Finset.card e).trans (Finset.card_image_of_injOn (i.mono (show (↑pool:Set α)⊆↑U from y))),
      fun a ha=>(Finset.mem_filter.mp ha).2⟩
#print axioms Recovered.clean
end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Move51
theorem tightPrice44 (t n m v e b u z i a J l gap hG:ℤ)
    (pn:0≤ n) (pm:0≤ m) (pv:0≤ v)
    (hn:0≤ e) (hb:0≤ b) (hu:0≤ u) (hz:0≤ z) (hi:0≤ i) (ha:0≤ a) (hm:a≤ i)
    (jp:0≤ J) (jn:J≤ m) (jt:J≤ z) (ln:0≤ l) (lm:l≤ n) (gn:0≤ gap)
    (big:2097163+11*v≤ 7*t+8*(n+m))
    (small:1000*t+1310*(2*n+m)≤ 301747000+1195*v)
    (cap:12*b+3*u+18*z+18*i+2*a+11*v+5*J+5*hG≤7*t-2097166+8*(n+m))
    (off:ℤ) (op:0≤ off)
    (wide:12*b+3*u+18*z+18*i+2*a+10*v+off+5*J+5*hG≤7*t-2097166+8*(n+m))
    (du:u≤ b) (jG:J≤ hG) (gT:hG≤ z)
    (τ E tags:ℤ)
    (tl:1000000*t+2417031*n+1208394*m-1109437*v-74473*τ+23848*(tags-v)<279381000000)
    (dτ:τ≤ t) (dE:E≤7*t-2097166+8*(n+m)-8*v) (hE:3*v≤ E)
    (t0:0≤ tags) (foldcredit:36≤ b→295000≤ t→t≤303000→b≤1300→z≤500→i≤500 →
       t+2*n+m≤362403 →
       660144287+18984*b+49309*z+21385*i+800000≤2281*t →
       660144287+18984*b+49309*z+21385*i+2 +
         2*(408*(22*(n+J)+8*(u+z)+z+5)+2400*v+1400*off+2400*i+100000)≤2281*t+6000*z+1200*u →
       22*(n+J)+8*(u+z)+z+5≤19800 →
       22*(n+J)+8*(u+z)+z+5+t+4*n+2*m+2*J+4*b+u+z≤120000+242403 →
       2400*t+62400*n+13320*m+51042*b+51042*z+30281*i+36200*J<808397425 →
       98000*t+217438*n+155720*m+2000*tags+16000*off <
         29673347000+148000*v+94500*b+148500*z+120250*i+19000*u+18282*J →
       101385*t+246478*n+165208*m+2000*tags+16000*off+1270*J <
         30713686000+148000*v+66000*b+120000*z+113795*i+19000*u →
       10315670+6*τ<37*t+51*E+57*(n+m)+12*tags)
    (gate:(100000000*t+92870000*n+130230000*m+241260000*J+150200000*z+165600000*i+84298*(7624*l)≤
      30172200000000+120220000*v∧b≤36) ∨
      (100000000*t+92870000*n+130230000*m+212460000*J+139000000*z+149000000*i+84298*(7624*l)≤
      30172200000000+120220000*v∧gap=b) ∨
      (36≤ b∧100000000*t+92870000*n+130230000*m+241260000*J+150200000*z+165600000*i+
      84298*(7624*l+6640*b-5312*gap)≤ 30172200000000+120220000*v+5050000000+415600000*b)):
    325223020740072-1085524375*t-3997480318*n-1214000000*m+1302626789*v+
      7000000*(n+m+v)+8223387500*b+9665000000*z+8578710000*i+1086000000*u+
      8451200000*(240+l+J)≤ 1352000000*(z-hG)+5100000000000+12460000000*gap+2783000000*J:=by
  rcases gate with ⟨g,h⟩|⟨g,h⟩|⟨h,g⟩
  · linarith
  · linarith
  · by_contra ng
    have:=foldcredit h (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
    linarith

theorem toll150 (t n m v b u z i J l gap hG off E:ℤ)
    (hv:0 ≤ v)
    (hb:0 ≤ b)
    (hu:0 ≤ u)
    (hz:0 ≤ z)
    (hi:0 ≤ i)
    (hJ:0 ≤ J)
    (hgap:0 ≤ gap)
    (hhG:0 ≤ hG)
    (hoff:0 ≤ off)
    (hE:0 ≤ E)
    (lm:l ≤ n)
    (wide:12*b+3*u+18*z+18*i+10*v+off+5*J+5*hG+E ≤ 7*t-2097166+8*(n+m))
    (short:1000*t+1310*(2*n+m) ≤ 302400759+1195*v)
    (badGraph:1352000000*(z-hG)+5160000000000+12460000000*gap+2783000000*J+200000000*(m-J-E) ≤ 325223020740072-1085524375*t-3997480318*n-1214000000*m+1302626789*v+7000000*(n+m+v)+8223387500*b+9665000000*z+8578710000*i+1086000000*u+8451200000*(320+l+J)) :
    2072*(t+4*n+2*m)+8288*z+7624*n+6640*b < 2072*(242163+2*v)+150000000:=by
  linarith only [hv,hb,hu,hz,hi,hJ,hgap,hhG,hoff,hE,lm,wide,short,badGraph]

/- A failed motion test on a small anchor or a full gap funds both folded plans
    and the terminal inequalities. E counts one-sites with nonzero middle coefficient. -/
set_option maxHeartbeats 18000000 in
theorem smallFold6451 (t n m v b u z i J l gap hG off τ E tags:ℤ)
    (hn:0 ≤ n)
    (hm:0 ≤ m)
    (hv:0 ≤ v)
    (hb:0 ≤ b)
    (hu:0 ≤ u)
    (hz:0 ≤ z)
    (hi:0 ≤ i)
    (hJ:0 ≤ J)
    (hl:0 ≤ l)
    (hgap:0 ≤ gap)
    (hhG:0 ≤ hG)
    (hoff:0 ≤ off)
    (hE:0 ≤ E)
    (du:u ≤ b)
    (jG:J ≤ hG)
    (gT:hG ≤ z)
    (jn:J ≤ m)
    (lm:l ≤ n)
    (cap:12*b+3*u+18*z+18*i+11*v+5*J+5*hG+E ≤ 7*t-2097166+8*(n+m))
    (wide:12*b+3*u+18*z+18*i+10*v+off+5*J+5*hG+E ≤ 7*t-2097166+8*(n+m))
    (tail:1000000*t+2417031*n+1208394*m-1109437*v-74473*τ+23848*(tags-v) ≤ 280020000000)
    (pole:τ+4*z+4*i ≤ t)
    (badGraph:1352000000*(z-hG)+5160000000000+12460000000*gap+2783000000*J+200000000*(m-J-E) ≤ 325223020740072-1085524375*t-3997480318*n-1214000000*m+1302626789*v+7000000*(n+m+v)+8223387500*b+9665000000*z+8578710000*i+1086000000*u+8451200000*(320+l+J))
    (gate:(100000000*t+165490000*n+130230000*m+84298*(5224*l)+241260000*J+150200000*z+165600000*i ≤ 30234100000000+120220000*v ∧ b ≤ 36) ∨
          (100000000*t+165490000*n+130230000*m+84298*(5224*l)+212460000*J+139000000*z+149000000*i ≤ 30234100000000+120220000*v ∧ b ≤ gap) ∨
          (100000000*t+165490000*n+130230000*m+84298*(5224*l+6640*b-5312*gap)+241260000*J+150200000*z+165600000*i ≤ 30239150000000+120220000*v+415600000*b ∧ 36≤b ∧ gap≤b ∧ b≤gap)):
    285000 ≤ t ∧
    t ≤ 309126 ∧
    b+z ≤ 1800 ∧
    i ≤ 1000 ∧
    2*(408*(22*(n+J)+8*(u+hG)+z+5)+2400*v+1400*off+2400*i+100000)+661491969+18984*b+49309*z+21385*i ≤ 2281*t+22272*z+2*(2280*z+720*hG+600*u+2286*n+580*m+3412*J) ∧
    22*(n+J)+8*(u+hG)+z+5 ≤ 39800 ∧
    22*(n+J)+8*(u+hG)+z+5+t+4*n+2*m+2*J+4*b+u+z ≤ 362163 ∧
    2400*t+62400*n+13320*m+51042*b+51042*z+30281*i+36200*J < 805501425 ∧
    98000*t+217438*n+155720*m+2000*tags+16000*off < 29668409600+148000*v+94500*b+148500*z+120250*i+19000*u+160000*J ∧
    101385*t+246478*n+165208*m+2000*tags+16000*off < 30707184400+148000*v+66000*b+120000*z+113795*i+19000*u+160000*J ∧
    t+2*n+m ≤ 362163:=by
  rcases gate with ⟨noMotion,regime⟩|⟨noMotion,regime⟩|⟨pulse,big,parG,complete⟩
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · linarith only [hn,hv,hu,hi,hgap,hoff,hE,jG,gT,lm,wide,badGraph,regime,noMotion]
    · linarith only [hn,hm,hi,hgap,hhG,hE,du,jn,lm,cap,badGraph,regime,noMotion]
    · linarith only [hn,hm,hv,hu,hi,hJ,hl,hhG,hE,cap,regime,noMotion]
    · linarith only [hn,hm,hv,hb,hu,hz,hJ,hl,hhG,hE,cap,noMotion]
    · linarith only [hn,hm,hv,hz,hJ,hl,hgap,hE,du,jG,wide,badGraph,regime,noMotion]
    · linarith only [hv,hi,hl,hgap,hE,du,jG,gT,jn,cap,badGraph,regime,noMotion]
    · linarith only [hv,hi,hl,hgap,hE,du,jG,gT,jn,cap,badGraph,regime,noMotion]
    · linarith only [hn,hv,hu,hi,hl,hgap,hhG,hE,jG,cap,badGraph,regime,noMotion]
    · linarith only [hv,hz,hi,hJ,hgap,hoff,hE,du,jG,lm,wide,tail,badGraph,pole,regime,noMotion]
    · linarith only [hv,hz,hi,hJ,hgap,hoff,hE,du,jG,lm,wide,tail,badGraph,pole,regime,noMotion]
    · linarith only [hn,hm,hi,hgap,hhG,hE,du,jG,lm,cap,badGraph,regime,noMotion]
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · linarith only [hn,hv,hb,hu,hi,hoff,hE,jG,gT,lm,wide,badGraph,regime,noMotion]
    · linarith only [hn,hm,hb,hz,hhG,hE,du,jn,lm,cap,badGraph,regime,noMotion]
    · linarith only [hn,hm,hv,hu,hi,hJ,hl,hhG,hE,cap,badGraph,regime,noMotion]
    · linarith only [hn,hm,hv,hb,hu,hz,hJ,hl,hhG,hE,cap,noMotion]
    · linarith only [hn,hm,hv,hu,hz,hl,hhG,hE,du,jn,wide,badGraph,regime,noMotion]
    · linarith only [hv,hb,hi,hl,hE,du,jG,gT,jn,cap,badGraph,regime,noMotion]
    · linarith only [hv,hb,hi,hl,hE,du,jG,gT,jn,cap,badGraph,regime,noMotion]
    · linarith only [hn,hv,hb,hu,hi,hl,hE,jG,gT,cap,badGraph,regime,noMotion]
    · linarith only [hv,hu,hz,hl,hE,du,jG,gT,lm,cap,wide,tail,badGraph,pole,regime,noMotion]
    · linarith only [hv,hu,hz,hl,hE,du,jG,gT,lm,cap,wide,tail,badGraph,pole,regime,noMotion]
    · linarith only [hn,hm,hb,hz,hE,du,jG,jn,lm,cap,badGraph,regime,noMotion]

  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · linarith only [hn,hv,hu,hi,hoff,hE,jG,gT,lm,wide,badGraph,big,pulse,complete]
    · linarith only [hn,hm,hi,hhG,hE,du,jn,lm,cap,badGraph,big,pulse,complete]
    · linarith only [hn,hm,hv,hu,hi,hJ,hl,hhG,hE,cap,badGraph,pulse,complete]
    · linarith only [hn,hm,hv,hu,hJ,hl,hhG,hE,gT,cap,badGraph,parG,pulse]
    · linarith only [hn,hm,hv,hJ,hl,hoff,hE,du,jG,gT,wide,badGraph,pulse,complete]
    · linarith only [hv,hi,hl,hE,du,jG,gT,jn,cap,badGraph,big,pulse,complete]
    · linarith only [hv,hi,hl,hE,du,jG,gT,jn,cap,badGraph,big,pulse,complete]
    · linarith only [hn,hv,hu,hi,hJ,hl,hE,jG,cap,badGraph,big,pulse,complete]
    · linarith only [hv,hi,hJ,hoff,hE,du,jG,gT,lm,wide,tail,pole,badGraph,big,pulse,complete]
    · linarith only [hv,hi,hJ,hoff,hE,du,jG,gT,lm,wide,tail,pole,badGraph,big,pulse,complete]
    · linarith only [hn,hm,hi,hhG,hE,du,jn,lm,cap,badGraph,big,pulse,complete]

#print axioms tightPrice44
end ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Move51
end
