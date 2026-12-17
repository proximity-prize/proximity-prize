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
  have v:=natDegree_mul_le (p:=X) (q:=H)
  rw [natDegree_X] at v
  have m:=natDegree_mul_le (p:=X*H) (q:=b)
  have w:=natDegree_mul_le (p:=X*H*b) (q:=a)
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
  tlo:285900≤t
  thi:t≤308000
  blo:b≤2030
  zlo:z≤1000
  ilo:ix≤1000
  mix:b+z≤2030

def Offer44 (t b z ix S T c:ℕ):Prop:=
  ∃ (q:Layout) (k jp:ℕ),
    q.ws=1048575+b+2*z+ix∧q.D=b+z ∧
    q.R=q.ws+(4*1048575+t+4*z)∧q.W=q.ws+3*(4*1048575+t+4*z)-2 ∧
    q.M=65∧q.ceiling=124∧q.i=82∧q.l=96∧q.col 1≤110 ∧
    0< k∧0< jp∧2*q.L+12*q.D<2*S ∧
    2*q.L+12*q.D<2*(k+(S-T))+q.W+3*q.D ∧
    2*q.L+12*q.D<2*(jp+(S-2*T))+2*(q.W+3*q.D) ∧
    190*k+c<q.count

namespace Funds44

variable {t b z ix S T c₀ c₁ E:ℕ}

private def nn (j:Fin 4) (k:Fin 2):ℕ:=62-7*j.val-3*k.val
private def ws (b z ix:ℕ):=1048575+b+2*z+ix
private def W (t b z ix:ℕ):=13631473+b+14*z+ix+3*t
private def R (t b z ix:ℕ):=ws b z ix+(4*1048575+t+4*z)
private def pp (t b z ix S:ℕ) (j:Fin 4) (k:Fin 2):ℕ:=
  (2*S-2+(13*j.val+5*k.val)*(b+z)-
    (2*65*(b+z)+j.val*W t b z ix+k.val*R t b z ix))/2

private theorem fit (f:Funds44 t b z ix) (s:65064604+8*t≤ S+8*241923+120200)
    (j:Fin 4) (k:Fin 2):nn j k*(ws b z ix-2*(b+z))≤ pp t b z ix S j k:=by
  rcases f with ⟨ta,tb,bb,zz,ii,bz⟩
  fin_cases j <;> fin_cases k <;> norm_num [nn,pp,W,R,ws] <;> ring_nf <;> omega

private theorem pay (f:Funds44 t b z ix) (s:65064604+8*t≤ S+8*241923+120200)
    (j:Fin 4) (k:Fin 2):
    2*pp t b z ix S j k+2*65*(b+z)+j.val*W t b z ix+k.val*R t b z ix ≤
    2*(S-1-6*(b+z))+12*(b+z)+(13*j.val+5*k.val)*(b+z):=by
  rcases f with ⟨ta,tb,bb,zz,ii,bz⟩
  fin_cases j <;> fin_cases k <;> norm_num [pp,W,R,ws] <;> ring_nf <;> omega

private def lay (f:Funds44 t b z ix) (s:65064604+8*t≤ S+8*241923+120200):Layout where
  D:=b+z
  ws:=ws b z ix
  R:=R t b z ix
  W:=W t b z ix
  M:=65
  L:=S-1-6*(b+z)
  n:=nn
  P:=pp t b z ix S
  wide:=by have:=f.blo;unfold ws;omega
  room:=by rcases f with ⟨ta,tb,bb,zz,ii,bz⟩;unfold W;omega
  den:=by intro j k;fin_cases j <;> fin_cases k <;> decide
  fit:=fit f s
  pay:=pay f s

private theorem dim (f:Funds44 t b z ix) (s:65064604+8*t≤ S+8*241923+120200):
    (lay f s).ceiling=124∧(lay f s).i=82∧(lay f s).l=96∧(lay f s).col 1≤110:=by
  exact ⟨rfl,rfl,rfl,by change 110 ≤ (110:ℕ);exact le_rfl⟩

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

private theorem cells (f:Funds44 t b z ix) (s:65064604+8*t≤ S+8*241923+120200):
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
private theorem positive (f:Funds44 t b z ix) (tr:7393705+2*t≤ T+483846+120200):
    2≤ amt t b z ix T:=by
  rcases f with ⟨ta,tb,bb,zz,ii,bz⟩
  unfold amt W
  omega

private theorem offer {c:ℕ} (f:Funds44 t b z ix)
    (s:65064604+8*t≤ S+8*241923+120200)
    (tr:7393705+2*t≤ T+483846+120200)
    (room:2*c+190*amt t b z ix T+fee t b z ix<816*S):Offer44 t b z ix S T c:=by
  obtain ⟨ht,hi,hl,hc⟩:=dim f s
  have hk:=positive f tr
  refine ⟨lay f s,amt t b z ix T/2,amt t b z ix T,rfl,rfl,rfl,?_,rfl,ht,hi,hl,hc,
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
  · have:=cells f s
    omega

def scheme52 (t b z ix S T E c₀ c₁:ℕ):Prop:=
  2*(145*c₀+263*c₁)+408*(fee t b z ix+526*(5*1478741+2*E)) <
     408*(816*S+146*T+190*(W t b z ix+3*(b+z)))

theorem scheme52_intro {t b z ix S T E c₀ c₁:ℕ}
    (cost:2*(145*c₀+263*c₁)+408*(30349954124+24836*b+53780*z+1824*t+21648*ix+526*(5*1478741+2*E)) <
     408*(816*S+146*T+190*(13631473+b+14*z+ix+3*t+3*(b+z)))):
    scheme52 t b z ix S T E c₀ c₁:=cost

theorem offers (f:Funds44 t b z ix) (e:E+3*1478741=4*1048575+t)
    {Debt:ℕ} (s:44*1478741+8*E≤ S+Debt) (sd:Debt≤37000) (tr:5*1478741+2*E+Debt≤ T+120200)
    (cost:scheme52 t b z ix S T E c₀ c₁):
    Offer44 t b z ix S T c₀∨Offer44 t b z ix (S+T-(5*1478741+2*E)) T c₁:=by
  have ht:7393705+2*t≤ T+483846+120200:=by omega
  by_cases a:2*c₀+190*amt t b z ix T+fee t b z ix<816*S
  · exact Or.inl (offer f (by omega) ht a)
  refine Or.inr (offer f (by omega) ht ?_)
  have:=positive f ht
  unfold scheme52 at cost
  unfold amt at this a ⊢
  omega

end Funds44
end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Move51

#print axioms ProximityPrize.SubmissionBinaryLower.Darboux51.Sections51.Move51.Funds44.offers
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
   rw [e y hy,Z]
   ring

theorem labels {α β:Type} [DecidableEq α] [DecidableEq β] {U:Finset α} {T:Finset β} {v:α→β}
    (i:Set.InjOn v ↑U) (s:T⊆U.image v):
    ∃Y:Finset α,Y⊆U∧T.card=Y.card∧(∀y∈Y,v y∈T):=by
   let Y:=U.filter (fun y=>v y∈T)
   have y:Y⊆U:=Finset.filter_subset _ _
   have e:T=Y.image v:=by
     ext t
     constructor
     · intro ht
       obtain ⟨a,ha,e⟩:=Finset.mem_image.mp (s ht)
       exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,e.symm ▸ ht⟩,e⟩
     intro ht
     obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp ht
     exact (Finset.mem_filter.mp ha).2
   exact ⟨Y,y,(congrArg Finset.card e).trans (Finset.card_image_of_injOn (i.mono (show (↑Y:Set α)⊆↑U from y))),
      fun a ha=>(Finset.mem_filter.mp ha).2⟩
#print axioms Recovered.clean
end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
