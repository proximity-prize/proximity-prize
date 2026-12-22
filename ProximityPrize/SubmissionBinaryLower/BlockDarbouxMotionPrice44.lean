import ProximityPrize.SubmissionBinaryLower.BlockDarbouxSharpCC51
set_option Elab.async false
local notation (priority := high) "X" => Polynomial.X
section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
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
 ·exact natDegree_le_natDegree (degree_mod_lt _ rn).le
 ·refine ⟨a*U+s*((b*U)/r),?_⟩
  linear_combination -U*e+s*(EuclideanDomain.mod_add_div (b*U) r) -
   (r*s*((b*U)/r))*CharTwo.two_eq_zero (R:=K[X])+(b*U*s)*CharTwo.two_eq_zero (R:=K[X])
theorem e_deg (a b H:K[X]):
  (rP a b H).natDegree≤H.natDegree+b.natDegree+a.natDegree:=by
 have v:=natDegree_mul_le (p:=X) (q:=H)
 rw[natDegree_X] at v
 have m:=natDegree_mul_le (p:=X*H) (q:=b)
 have w:=natDegree_mul_le (p:=X*H*b) (q:=a)
 exact (natDegree_derivative_le _).trans (by omega)
theorem g_deg (a b H:K[X]):
  (wP a b H).natDegree≤2*b.natDegree+2*H.natDegree+(rP a b H).natDegree-2:=by
 have v:=natDegree_mul_le (p:=b^2) (q:=H^2)
 rw[natDegree_pow,natDegree_pow] at v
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
 ·by_cases cn:c=0
  ·simp[cn]
  have k:=natDegree_add_le a (μ*b)
  have m:=natDegree_mul_le (p:=μ) (q:=b)
  rw[eq,natDegree_mul rn cn] at k
  omega
 ·rw[←map_mul,←eq,map_add,map_mul,yn];ring
end Move51
end Sections51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Move51
open scoped Classical
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
noncomputable section
structure Funds44 (t b z ix:ℕ):Prop where
 tlo:240003≤t
 thi:t≤335600
 blo:b≤5100
 zlo:z≤2500
 ilo:ix≤2500
 mix:b+z≤5100
def Offer44 (t b z ix S T c:ℕ):Prop:=
 ∃ (q:Layout) (k jp:ℕ),
  q.ws=1048575+b+2*z+ix∧q.D=b+z ∧
  q.R=q.ws+(4*1048575+t+4*z)∧q.W=q.ws+3*(4*1048575+t+4*z)-2 ∧
  q.M=65∧q.ceiling≤124∧q.i≤82∧q.l≤96∧q.col 1≤110∧q.col 4≤66 ∧
  0< k∧0< jp∧2*q.L+12*q.D<2*S+60*z ∧
  2*q.L+12*q.D<2*(k+(S-T))+q.W+3*q.D+60*z ∧
  2*q.L+12*q.D<2*(jp+(S-2*T))+2*(q.W+3*q.D)+60*z ∧
  190*k+65*jp+c+4650*z<q.count
namespace Funds44
variable {t b z ix S T c₀ c₁ E:ℕ}
private def nn (j:Fin 5) (k:Fin 2):ℕ:=62-7*j.val-3*k.val-(if j=4 then 1 else 0)
private def ws (b z ix:ℕ):=1048575+b+2*z+ix
private def W (t b z ix:ℕ):=13631473+b+14*z+ix+3*t
private def R (t b z ix:ℕ):=ws b z ix+(4*1048575+t+4*z)
private def pp (t b z ix S:ℕ) (j:Fin 5) (k:Fin 2):ℕ:=
 (2*(S+30*z)-2+(13*j.val+5*k.val)*(b+z)-
  (2*65*(b+z)+j.val*W t b z ix+k.val*R t b z ix))/2
private def trim (n a p:ℕ):=if n*a≤p then n else n-1
private theorem trimLe (n a p:ℕ):trim n a p≤n:=by unfold trim;split<;>omega
private theorem trimCost (n a p:ℕ):
   (n+1)*(p+1)-((n+1)*n/2)*a≤
    (trim n a p+1)*(p+1)-((trim n a p+1)*trim n a p/2)*a:=by
 unfold trim
 split
 ·exact le_rfl
 next h=>
  cases n with
  | zero=>simp at h
  | succ n=>
   rw[Nat.succ_sub_one]
   have v:(n+1+1)*(n+1)/2=(n+1)*n/2+(n+1):=by
    rw[show (n+1+1)*(n+1)=(n+1)*n+2*(n+1) by ring]
    omega
   rw[v,add_mul (n+1) 1 (p+1),one_mul,add_mul _ (n+1) a]
   omega
private theorem fit (f:Funds44 t b z ix) (s:65036444+8*t≤ S+8*240003+170000)
  (j:Fin 5) (k:Fin 2):trim (nn j k) (ws b z ix-2*(b+z)) (pp t b z ix S j k)*(ws b z ix-2*(b+z))≤ pp t b z ix S j k:=by
 unfold trim
 split
 ·assumption
 rcases f with ⟨ta,tb,bb,zz,ii,bz⟩
 fin_cases j<;>fin_cases k<;>norm_num[nn,pp,W,R,ws]<;>ring_nf<;>omega
private theorem pay (f:Funds44 t b z ix) (s:65036444+8*t≤ S+8*240003+170000)
  (j:Fin 5) (k:Fin 2):
  2*pp t b z ix S j k+2*65*(b+z)+j.val*W t b z ix+k.val*R t b z ix ≤
  2*(S+30*z-1-6*(b+z))+12*(b+z)+(13*j.val+5*k.val)*(b+z):=by
 rcases f with ⟨ta,tb,bb,zz,ii,bz⟩
 fin_cases j<;>fin_cases k<;>norm_num[pp,W,R,ws]<;>ring_nf<;>omega
private def lay (f:Funds44 t b z ix) (s:65036444+8*t≤ S+8*240003+170000):Layout where
 D:=b+z
 ws:=ws b z ix
 R:=R t b z ix
 W:=W t b z ix
 M:=65
 L:=S+30*z-1-6*(b+z)
 n:=fun j k=>trim (nn j k) (ws b z ix-2*(b+z)) (pp t b z ix S j k)
 P:=pp t b z ix S
 wide:=by have:=f.blo;unfold ws;omega
 room:=by rcases f with ⟨ta,tb,bb,zz,ii,bz⟩;unfold W;omega
 den:=by
  intro j k
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right (trimLe _ _ _) _) _)
    (by fin_cases j<;>fin_cases k<;>decide)
 fit:=fit f s
 pay:=pay f s
private theorem dim (f:Funds44 t b z ix) (s:65036444+8*t≤ S+8*240003+170000):
  (lay f s).ceiling≤124∧(lay f s).i≤82∧(lay f s).l≤96∧(lay f s).col 1≤110∧(lay f s).col 4≤66:=by
 have col (j:Fin 5):(lay f s).col j≤max (2*nn j 0) (5+2*nn j 1):=
  max_le_max (Nat.mul_le_mul_left _ (trimLe _ _ _)) (Nat.add_le_add_left (Nat.mul_le_mul_left _ (trimLe _ _ _)) _)
 have c0:(lay f s).col 0≤124:=col 0
 have c1:(lay f s).col 1≤110:=col 1
 have c2:(lay f s).col 2≤96:=col 2
 have c3:(lay f s).col 3≤82:=col 3
 have c4:(lay f s).col 4≤66:=col 4
 unfold Layout.ceiling Layout.l Layout.i
 omega
private def fee (t b z ix:ℕ):=36208342194+27990*b+43441*z+2635*t+23991*ix
private def cell (q:Layout) (j:Fin 5) (k:Fin 2):ℕ:=
 (q.n j k+1)*(q.P j k+1)-((q.n j k+1)*q.n j k/2)*(q.ws-2*q.D)
private theorem flatCount (q:Layout):
  q.count=cell q 0 0+cell q 0 1+cell q 1 0+cell q 1 1+cell q 2 0+cell q 2 1+cell q 3 0+cell q 3 1+cell q 4 0+cell q 4 1:=by
 simp[Layout.count,cell,Fin.sum_univ_succ,add_assoc]
private theorem cents (N U S V C:ℕ):
  2*(N+1)*S+(N+1)*V≤2*((N+1)*((2*S-2+V-C)/2+1)-((N+1)*N/2)*U)
    + (N+1)*(1+C)+2*((N+1)*N/2)*U:=by
 have p:2*S+V≤2*((2*S-2+V-C)/2)+C+3:=by omega
 have y:=Nat.mul_le_mul_left (N+1) p
 have z:=(show ∀ x y:ℕ,x≤ x-y+y from by omega) ((N+1)*((2*S-2+V-C)/2+1)) (((N+1)*N/2)*U)
 linarith only[y,z]
private theorem cells (f:Funds44 t b z ix) (s:65036444+8*t≤ S+8*240003+170000):
  946*S+9300*z≤2*(lay f s).count+fee t b z ix:=by
 have each (j:Fin 5) (k:Fin 2):2*(nn j k+1)*(S+30*z)+(nn j k+1)*((13*j.val+5*k.val)*(b+z))
   ≤2*cell (lay f s) j k+(nn j k+1)*(1+(2*65*(b+z)+j.val*W t b z ix+k.val*R t b z ix))
    +2*((nn j k+1)*nn j k/2)*(ws b z ix-2*(b+z)):=by
  apply le_trans _ (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2
   (trimCost (nn j k) (ws b z ix-2*(b+z)) (pp t b z ix S j k))) _) _)
  exact cents (nn j k) (ws b z ix-2*(b+z)) (S+30*z) ((13*j.val+5*k.val)*(b+z))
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
 have a40:=each 4 0
 have a41:=each 4 1
 norm_num[nn,W,R,ws] at bu a00 a01 a10 a11 a20 a21 a30 a31 a40 a41
 rw[flatCount]
 unfold fee
 linarith only[bu,a00,a01,a10,a11,a20,a21,a30,a31,a40,a41]
private def amt (t b z ix T:ℕ):=2*T-(W t b z ix+3*(b+z))
private theorem positive (f:Funds44 t b z ix) (tr:7390505+2*t≤ T+480006+170000):
  2≤ amt t b z ix T:=by
 rcases f with ⟨ta,tb,bb,zz,ii,bz⟩
 unfold amt W
 omega
private theorem offer {c:ℕ} (f:Funds44 t b z ix)
  (s:65036444+8*t≤ S+8*240003+170000)
  (tr:7390505+2*t≤ T+480006+170000)
  (room:2*c+320*amt t b z ix T+fee t b z ix<946*S):Offer44 t b z ix S T c:=by
 obtain ⟨ht,hi,hl,hc,hd⟩:=dim f s
 have hk:=positive f tr
 refine ⟨lay f s,amt t b z ix T/2,amt t b z ix T,rfl,rfl,rfl,?_,rfl,ht,hi,hl,hc,hd,
  by omega,by omega, ?_, ?_, ?_, ?_⟩
 ·change W t b z ix=ws b z ix+3*(4*1048575+t+4*z)-2
  unfold W ws
  omega
 ·change 2*(S+30*z-1-6*(b+z))+12*(b+z)<2*S+60*z
  have:=f.blo
  have:=f.zlo
  have:=f.tlo
  omega
 ·dsimp only[lay,amt]
  have:=f.blo
  have:=f.zlo
  have:=f.tlo
  omega
 ·dsimp only[lay,amt]
  have:=f.blo
  have:=f.zlo
  have:=f.tlo
  omega
 ·have:=cells f s
  omega
def scheme52 (t b z ix S T E c₀ c₁:ℕ):Prop:=
 2*(4*c₀+21*c₁)+25*fee t b z ix+19866*(5*1478101+2*E) <
   25*(946*S+320*(W t b z ix+3*(b+z)))+3866*T
theorem scheme52_intro {t b z ix S T E c₀ c₁:ℕ}
  (cost:2*(4*c₀+21*c₁)+25*(36208342194+27990*b+43441*z+2635*t+23991*ix)+19866*(5*1478101+2*E) <
   25*(946*S+320*(13631473+b+14*z+ix+3*t+3*(b+z)))+3866*T):
  scheme52 t b z ix S T E c₀ c₁:=cost
theorem offers (f:Funds44 t b z ix) (e:E+3*1478101=4*1048575+t)
  {Debt:ℕ} (s:44*1478101+8*E≤ S+Debt) (sd:Debt≤90000) (tr:5*1478101+2*E+Debt≤ T+170000)
  (cost:scheme52 t b z ix S T E c₀ c₁):
  Offer44 t b z ix S T c₀∨Offer44 t b z ix (S+T-(5*1478101+2*E)) T c₁:=by
 have ht:7390505+2*t≤ T+480006+170000:=by omega
 by_cases a:2*c₀+320*amt t b z ix T+fee t b z ix<946*S
 ·exact Or.inl (offer f (by omega) ht a)
 refine Or.inr (offer f (by omega) ht ?_)
 have:=positive f ht
 unfold scheme52 at cost
 unfold amt at this a ⊢
 omega
end Funds44
end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Move51
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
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
  ·have a:=natDegree_mul_le (p:=c) (q:=g)
   have m:=Finset.card_sdiff_add_card_eq_card ts
   omega
  intro y hy
  obtain ⟨hy,p⟩:=Finset.mem_filter.mp hy
  rw[map_mul] at p
  refine ⟨right_ne_zero_of_mul p,?_⟩
  apply mul_left_cancel₀ (left_ne_zero_of_mul p)
  rw[e y hy,Z]
  ring
theorem labels {α β:Type} [DecidableEq α] [DecidableEq β] {U:Finset α} {T:Finset β} {v:α→β}
  (i:Set.InjOn v ↑U) (s:T⊆U.image v):
  ∃Y:Finset α,Y⊆U∧T.card=Y.card∧(∀y∈Y,v y∈T):=by
  let Y:=U.filter (fun y=>v y∈T)
  have y:Y⊆U:=Finset.filter_subset _ _
  have e:T=Y.image v:=by
   ext t
   constructor
   ·intro ht
    obtain ⟨a,ha,e⟩:=Finset.mem_image.mp (s ht)
    exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,e.symm ▸ ht⟩,e⟩
   intro ht
   obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp ht
   exact (Finset.mem_filter.mp ha).2
  exact ⟨Y,y,(congrArg Finset.card e).trans (Finset.card_image_of_injOn (i.mono (show (↑Y:Set α)⊆↑U from y))),
   fun a ha=>(Finset.mem_filter.mp ha).2⟩
