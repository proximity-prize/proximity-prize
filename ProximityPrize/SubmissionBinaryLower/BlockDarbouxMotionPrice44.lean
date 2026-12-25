import ProximityPrize.SubmissionBinaryLower.BlockDarbouxSharpCC51
set_option linter.all false
set_option Elab.async false
local notation (priority := high) "X" => Polynomial.X
section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option maxHeartbeats 2000000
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
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable section
structure Funds44 (t b z ix:ℕ):Prop where
 tlo:224000≤t
 thi:t≤345000
 blo:b≤6800
 zlo:z≤3300
 ilo:ix≤3200
 mix:b+z≤6800
 room65:4*b+17*z+13*ix+189521≤t
def Offer44 (t b z ix δ S T c cut:ℕ):Prop:=
 ∃ (q:Layout) (k:ℕ),
  q.ws=1048575+b+2*z+ix∧q.D=b+z ∧
  q.R=q.ws+(4*1048575+t+δ+4*z)∧q.W=q.ws+3*(4*1048575+t+δ+4*z)-2 ∧
  q.M=70∧q.ceiling≤124∧q.col 1≤69∧q.col 2≤14 ∧
  0< k∧2*q.L+12*q.D<2*S+60*z+64*cut ∧
  2*q.L+12*q.D<2*(k+(S-4*T))+4*(q.W+3*q.D)+60*z ∧
  13*k+c+2284*z<q.count
namespace Funds44
variable {t b z ix δ S T c₀ c₁ E:ℕ}
private def nn (j:Fin 3) (k:Fin 2):ℕ:=
 match j.val,k.val with
 | 0,0 => 62
 | 0,_ => 59
 | 1,0 => 34
 | 1,_ => 32
 | _,0 => 6
 | _,_ => 3
private def ws (b z ix:ℕ):=1048575+b+2*z+ix
private def W (t b z ix δ:ℕ):=13631473+b+14*z+ix+3*t+3*δ
private def R (t b z ix δ:ℕ):=ws b z ix+(4*1048575+t+δ+4*z)
private def pp (t b z ix δ S:ℕ) (j:Fin 3) (k:Fin 2):ℕ:=
 (2*(S+30*z)-2+(52*j.val+5*k.val)*(b+z)-
  (2*70*(b+z)+4*j.val*W t b z ix δ+k.val*R t b z ix δ))/2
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
private theorem fit (f:Funds44 t b z ix) (de:δ≤4*ix+2) (s:63106800+8*t≤ S+190000)
  (j:Fin 3) (k:Fin 2):trim (nn j k) (ws b z ix-2*(b+z)) (pp t b z ix δ S j k)*(ws b z ix-2*(b+z))≤ pp t b z ix δ S j k:=by
 unfold trim
 split
 ·assumption
 rcases f with ⟨ta,tb,bb,zz,ii,bz,cost65⟩
 fin_cases j<;>fin_cases k<;>norm_num[nn,pp,W,R,ws]<;>ring_nf<;>omega
private theorem pay (f:Funds44 t b z ix) (de:δ≤4*ix+2) (s:63106800+8*t≤ S+190000)
  (j:Fin 3) (k:Fin 2):
  2*pp t b z ix δ S j k+2*70*(b+z)+4*j.val*W t b z ix δ+k.val*R t b z ix δ ≤
  2*(S+30*z-1-6*(b+z))+12*(b+z)+(52*j.val+5*k.val)*(b+z):=by
 rcases f with ⟨ta,tb,bb,zz,ii,bz,cost65⟩
 fin_cases j<;>fin_cases k<;>norm_num[pp,W,R,ws]<;>ring_nf<;>omega
private def lay (f:Funds44 t b z ix) (de:δ≤4*ix+2) (s:63106800+8*t≤ S+190000):Layout where
 D:=b+z
 ws:=ws b z ix
 R:=R t b z ix δ
 W:=W t b z ix δ
 M:=70
 L:=S+30*z-1-6*(b+z)
 n:=fun j k=>trim (nn j k) (ws b z ix-2*(b+z)) (pp t b z ix δ S j k)
 P:=pp t b z ix δ S
 wide:=by have:=f.blo;unfold ws;omega
 room:=by rcases f with ⟨ta,tb,bb,zz,ii,bz,cost65⟩;unfold W;omega
 den:=by
  intro j k
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right (trimLe _ _ _) _) _)
    (by fin_cases j<;>fin_cases k<;>decide)
 fit:=fit f de s
 pay:=pay f de s
private theorem dim (f:Funds44 t b z ix) (de:δ≤4*ix+2) (s:63106800+8*t≤ S+190000):
  (lay f de s).ceiling≤124∧(lay f de s).col 1≤69∧(lay f de s).col 2≤14:=by
 have col (j:Fin 3):(lay f de s).col j≤max (2*nn j 0) (5+2*nn j 1):=
  max_le_max (Nat.mul_le_mul_left _ (trimLe _ _ _)) (Nat.add_le_add_left (Nat.mul_le_mul_left _ (trimLe _ _ _)) _)
 have c0:(lay f de s).col 0≤124:=col 0
 have c1:(lay f de s).col 1≤69:=col 1
 have c2:(lay f de s).col 2≤12:=col 2
 unfold Layout.ceiling
 omega
private def fee (t b z ix δ:ℕ):=15635301307+13826*b+21185*z+1177*t+1177*δ+10203*ix
private def cell (q:Layout) (j:Fin 3) (k:Fin 2):ℕ:=
 (q.n j k+1)*(q.P j k+1)-((q.n j k+1)*q.n j k/2)*(q.ws-2*q.D)
private theorem flatCount (q:Layout):
  q.count=cell q 0 0+cell q 0 1+cell q 1 0+cell q 1 1+cell q 2 0+cell q 2 1:=by
 simp[Layout.count,cell,Fin.sum_univ_succ,add_assoc]
private theorem cents (N U S V C:ℕ):
  2*(N+1)*S+(N+1)*V≤2*((N+1)*((2*S-2+V-C)/2+1)-((N+1)*N/2)*U)
    + (N+1)*(1+C)+2*((N+1)*N/2)*U:=by
 have p:2*S+V≤2*((2*S-2+V-C)/2)+C+3:=by omega
 have y:=Nat.mul_le_mul_left (N+1) p
 have z:=(show ∀ x y:ℕ,x≤ x-y+y from by omega) ((N+1)*((2*S-2+V-C)/2+1)) (((N+1)*N/2)*U)
 linarith only[y,z]
private theorem cells (f:Funds44 t b z ix) (de:δ≤4*ix+2) (s:63106800+8*t≤ S+190000):
  404*S+4568*z≤2*(lay f de s).count+fee t b z ix δ:=by
 have each (j:Fin 3) (k:Fin 2):2*(nn j k+1)*(S+30*z)+(nn j k+1)*((52*j.val+5*k.val)*(b+z))
   ≤2*cell (lay f de s) j k+(nn j k+1)*(1+(2*70*(b+z)+4*j.val*W t b z ix δ+k.val*R t b z ix δ))
    +2*((nn j k+1)*nn j k/2)*(ws b z ix-2*(b+z)):=by
  apply le_trans _ (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2
   (trimCost (nn j k) (ws b z ix-2*(b+z)) (pp t b z ix δ S j k))) _) _)
  exact cents (nn j k) (ws b z ix-2*(b+z)) (S+30*z) ((52*j.val+5*k.val)*(b+z))
   (2*70*(b+z)+4*j.val*W t b z ix δ+k.val*R t b z ix δ)
 have bu:(ws b z ix-2*(b+z))+b=1048575+ix:=by have:=f.blo;unfold ws;omega
 have a00:=each 0 0
 have a01:=each 0 1
 have a10:=each 1 0
 have a11:=each 1 1
 have a20:=each 2 0
 have a21:=each 2 1
 norm_num[nn,W,R,ws] at bu a00 a01 a10 a11 a20 a21
 rw[flatCount]
 unfold fee
 linarith only[bu,a00,a01,a10,a11,a20,a21]
private def amt (t b z ix δ T:ℕ):=2*T-(W t b z ix δ+3*(b+z))
private theorem positive (f:Funds44 t b z ix) (de:δ≤4*ix+2) (tr:6910980+2*t≤ T+190000):
  2≤ amt t b z ix δ T:=by
 rcases f with ⟨ta,tb,bb,zz,ii,bz,cost65⟩
 unfold amt W
 omega
-- Spend the extra 32 orders once on the length. Raising k by the same
-- amount keeps the second inequality valid even without any new credit there.
private theorem offer {c cut:ℕ} (f:Funds44 t b z ix) (de:δ≤4*ix+2)
  (s:63106800+8*t≤ S+190000)
  (tr:6910980+2*t≤ T+190000)
  (room:2*c+52*amt t b z ix δ T+fee t b z ix δ<404*S+12096*cut):Offer44 t b z ix δ S T c cut:=by
 have s₁:63106800+8*t≤ (S+32*cut)+190000:=by omega
 obtain ⟨ht,hc,hd⟩:=dim f de s₁
 have hk:=positive f de tr
 refine ⟨lay f de s₁,2*amt t b z ix δ T+32*cut,rfl,rfl,rfl,?_,rfl,ht,hc,hd,
  by omega, ?_, ?_, ?_⟩
 ·change W t b z ix δ=ws b z ix+3*(4*1048575+t+δ+4*z)-2
  unfold W ws
  omega
 ·change 2*((S+32*cut)+30*z-1-6*(b+z))+12*(b+z)<2*S+60*z+64*cut
  have:=f.blo
  have:=f.zlo
  have:=f.tlo
  omega
 ·dsimp only[lay,amt]
  have:=f.blo
  have:=f.zlo
  have:=f.tlo
  omega
 ·have:=cells f de s₁
  omega
def scheme52 (t b z ix δ S T E cut c₀ c₁:ℕ):Prop:=
 2*(13*c₀+12*c₁)+25*fee t b z ix δ+4848*(7358980+2*E) <
   25*(404*S+52*(W t b z ix δ+3*(b+z)))+2248*T+341184*cut
theorem scheme52_intro {t b z ix δ S T E cut c₀ c₁:ℕ}
  (cost:2*(13*c₀+12*c₁)+25*(15635301307+13826*b+21185*z+1177*t+1177*δ+10203*ix)+4848*(7358980+2*E) <
   25*(404*S+52*(13631473+b+14*z+ix+3*t+3*δ+3*(b+z)))+2248*T+341184*cut):
  scheme52 t b z ix δ S T E cut c₀ c₁:=cost
/-- With six copies of the residual degree in the second plan, each
    cancelled degree supplies eight additional units to the second offer. -/
theorem offers {cut:ℕ} (f:Funds44 t b z ix) (de:δ≤4*ix+2) (e:E+3*1477620=4*1048575+t+14560)
  {Debt:ℕ} (s:64898800+8*E≤ S+Debt) (sd:Debt≤95000) (tr:7358980+2*E+Debt≤ T+190000)
  (cost:scheme52 t b z ix δ S T E cut c₀ c₁):
  Offer44 t b z ix δ S T c₀ cut∨Offer44 t b z ix δ (S+T+8*cut-(7358980+2*E)) T c₁ cut:=by
 have ht:6910980+2*t≤ T+190000:=by omega
 by_cases a:2*c₀+52*amt t b z ix δ T+fee t b z ix δ<404*S+12096*cut
 ·exact Or.inl (offer f de (by omega) ht a)
 refine Or.inr (offer f de (by omega) ht ?_)
 have:=positive f de ht
 unfold scheme52 at cost
 unfold amt at this a ⊢
 omega
end Funds44
end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Move51
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option maxHeartbeats 2000000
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
