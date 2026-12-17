import ProximityPrize.SubmissionBinaryLower.BlockDarbouxRank51
set_option autoImplicit false
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K : Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d : Hasse (FractionRing K[X])}
variable (N : Native (F:=K) d)

open Jet51
variable {h f A B g Γ R : BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

structure Block (K:Type) [Field K] where
  a : BiPoly K
  b : BiPoly K
  c : BiPoly K
  e : BiPoly K

namespace Block
variable {s : Finset (FractionRing K[X])} {C:BiPoly K} {n i j:ℕ} (p:Block K)

def holds (p:Block K) (h:BiPoly K) (d:Hasse E) (s:Finset E) :=
  ∀ y∈s,V(y) p.e=V(y) p.a*Z h d y^3+V(y) p.b*Z h d y^2+V(y) p.c*Z h d y

def cap (p:Block K) (n:ℕ) :=
  p.a.natDegree≤ n ∧ p.b.natDegree≤ n ∧ p.c.natDegree≤ n ∧ p.e.natDegree≤ n

def d₁ (p:Block K) (h:BiPoly K) (d:Hasse E) (y:E) :=
  V(y) p.c+V(y) p.a*Z h d y^2

def d₂ (p:Block K) (h:BiPoly K) (d:Hasse E) (y:E) :=
  V(y) p.b+V(y) p.a*Z h d y

def discr (p:Block K) := p.a*p.e+p.b*p.c

omit [CharP K 2] in
theorem dde (q:p.holds h d s) {y:E} (ys:y∈s) :
    V(y) p.discr=p.d₁ h d y*p.d₂ h d y := by
  simp only [discr,d₁,d₂,map_add,map_mul,q y ys]
  ring

omit [CharP K 2] in
theorem dm {u v:BiPoly K} (hu:u.natDegree≤ i) (hv:v.natDegree≤ j) :
    (u*v).natDegree≤ i+j := natDegree_mul_le.trans (Nat.add_le_add hu hv)
omit [CharP K 2] in
theorem da {u v:BiPoly K} (hu:u.natDegree≤ i) (hv:v.natDegree≤ i) :
    (u+v).natDegree≤ i := (natDegree_add_le _ _).trans (max_le hu hv)
omit [CharP K 2] in
theorem ds {u v:BiPoly K} (hu:u.natDegree≤ i) (hv:v.natDegree≤ i) :
    (u-v).natDegree≤ i := (natDegree_sub_le _ _).trans (max_le hu hv)

omit [CharP K 2] in
theorem dc (pc:p.cap n) : p.discr.natDegree≤ n+n :=
  da (dm pc.1 pc.2.2.2) (dm pc.2.1 pc.2.2.1)

def rest (p:Block K) (A B C:BiPoly K) :=
  A*A*p.c-A*B*p.b+(B*B+A*C)*p.a

def tail (p:Block K) (A B C:BiPoly K) :=
  A*A*p.e-A*C*p.b+B*C*p.a

omit [CharP K 2] in
theorem short (q:p.holds h d s) (r:common h d s A B C) (y:E) (ys:y∈s) :
    V(y) (p.tail A B C)=V(y) (p.rest A B C)*Z h d y := by
  simp only [tail,rest,map_add,map_sub,map_mul,r y ys,q y ys]
  ring

omit [CharP K 2] in
theorem costs (pc:p.cap n) (ac:A.natDegree≤2*n) (bc:B.natDegree≤2*n) (cc:C.natDegree≤2*n) :
    (p.rest A B C).natDegree≤5*n ∧ (p.tail A B C).natDegree≤5*n := by
  rw [show 5*n=2*n+2*n+n by omega]
  exact ⟨da (ds (dm (dm ac ac) pc.2.2.1) (dm (dm ac bc) pc.2.1))
            (dm (da (dm bc bc) (dm ac cc)) pc.1),
         da (ds (dm (dm ac ac) pc.2.2.2) (dm (dm ac cc) pc.2.1)) (dm (dm bc cc) pc.1)⟩

theorem test (r:common h d s A B C) (z:p.rest A B C=0) {y:E} (ys:y∈s)
    (an:V(y) A≠0) (bn:V(y) B≠0) (d1:p.d₁ h d y=0) :
    (p.d₂ h d y=0→ V(y) p.a=0) ∧ (V(y) p.a=0→ V(y) p.b=0) := by
  have e:=congrArg (V(y)) z
  simp only [rest,map_zero,map_add,map_sub,map_mul,r y ys] at e
  have g : V(y) B*V(y) B*V(y) p.a=V(y) A*V(y) B*p.d₂ h d y := by
    unfold d₂
    unfold d₁ at d1
    linear_combination e - V(y) A^2*d1 -
      (V(y) A*V(y) B*V(y) p.a*Z h d y)*CharTwo.two_eq_zero (R:=E)
  constructor
  · intro j
    rw [j,mul_zero] at g
    exact (mul_eq_zero.mp g).resolve_left (mul_ne_zero bn bn)
  · intro j
    simp only [d₂,j,mul_zero,zero_mul,add_zero] at g
    exact (mul_eq_zero.mp g.symm).resolve_left (mul_ne_zero an bn)
end Block

end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K : Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d : Hasse (FractionRing K[X])}
variable (N : Native (F:=K) d)

open Jet51
variable {h f A B g Γ R : BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Block
variable {s : Finset (FractionRing K[X])} {C:BiPoly K} {n i j:ℕ} (p:Block K)

def lock (h:BiPoly K) (d:Hasse E) (s:Finset E) (n:ℕ) :=
  ∀ t:Finset E, t⊆s → s.card≤2*t.card →
    ∀ A B C:BiPoly K, common h d t A B C → A.natDegree≤5*n → B.natDegree≤5*n →
      C.natDegree≤5*n → (A=0 ↔ B=0)

def quad (h:BiPoly K) (d:Hasse E) (s:Finset E) (n:ℕ) :=
  ∃ A B C:BiPoly K, A≠0 ∧ B≠0 ∧ common h d s A B C ∧ A.natDegree≤2*n ∧
    B.natDegree≤2*n ∧ C.natDegree≤2*n

theorem clearFirst (guard:lock h d s n) (q:p.holds h d s) (pc:p.cap n) (pa:p.a≠0) :
    p.discr≠0 := by
  intro z
  let t:=s.filter (fun y=>p.d₁ h d y=0)
  by_cases big:s.card≤2*t.card
  · have u:common h d t p.a 0 p.c:=by
      intro y hy
      have e: p.d₁ h d y=0:=(Finset.mem_filter.mp hy).2
      unfold d₁ at e
      rw [map_zero,zero_mul,add_zero]
      linear_combination e - V(y) p.a*Z h d y^2*CharTwo.two_eq_zero (R:=E)
    exact pa ((guard t (Finset.filter_subset _ _) big p.a 0 p.c u
      (pc.1.trans (by omega)) (by simp) (pc.2.2.1.trans (by omega))).mpr rfl)
  · have big2:s.card≤2*(s\t).card:=by
      have st:t⊆s:=Finset.filter_subset _ _
      rw [Finset.card_sdiff_of_subset st]
      omega
    have u:common h d (s\t) 0 p.a p.b:=by
      intro y hy
      have ys:=(Finset.mem_sdiff.mp hy).1
      have e:=p.dde q ys
      rw [z,map_zero] at e
      have r:=(mul_eq_zero.mp e.symm).resolve_left
        (fun h0=>(Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨ys,h0⟩))
      unfold d₂ at r
      rw [map_zero,zero_mul,zero_add]
      linear_combination r - V(y) p.a*Z h d y*CharTwo.two_eq_zero (R:=E)
    exact pa ((guard _ Finset.sdiff_subset big2 0 p.a p.b u
      (by simp) (pc.1.trans (by omega)) (pc.2.1.trans (by omega))).mp rfl)

omit [CharP K 2] in
theorem noRest (guard:lock h d s n) (q:p.holds h d s) (pc:p.cap n)
    (r:common h d s A B C) (ac:A.natDegree≤2*n) (bc:B.natDegree≤2*n)
    (cc:C.natDegree≤2*n) : p.rest A B C=0 := by
  have jo:common h d s 0 (p.rest A B C) (p.tail A B C) := by
    intro y ys
    rw [map_zero,zero_mul,zero_add,p.short q r y ys]
  have co:=p.costs pc ac bc cc
  exact (guard s (Finset.Subset.refl _) (by omega) _ _ _ jo (by simp) co.1 co.2).mp rfl

omit [CharP K 2] in
theorem noQuad (guard:lock h d s n) (none:¬quad h d s n)
    (r:common h d s A B C) (ac:A.natDegree≤2*n) (bc:B.natDegree≤2*n)
    (cc:C.natDegree≤2*n) : A=0 ∧ B=0 := by
  have e:=guard s (Finset.Subset.refl _) (by omega) A B C r
    (by omega) (by omega) (by omega)
  have z:A=0:=by
    by_contra v
    exact none ⟨A,B,C,v,fun t=>v (e.mpr t),r,ac,bc,cc⟩
  exact ⟨z,e.mp z⟩

omit [CharP K 2] in
theorem drop (q:p.holds h d s) (pa:p.a=0) :
    common h d s p.b p.c p.e := by
  intro y ys
  rw [q y ys,pa,map_zero,zero_mul,zero_add]

omit [CharP K 2] in
theorem matching (guard:lock h d s n) (none:¬quad h d s n)
    (q:p.holds h d s) (pc:p.cap n) (t:Block K) (u:t.holds h d s) (tc:t.cap n) :
    p.a*t.b=t.a*p.b ∧ p.a*t.c=t.a*p.c := by
  have r:common h d s (p.a*t.b-t.a*p.b) (p.a*t.c-t.a*p.c) (p.a*t.e-t.a*p.e) := by
    intro y ys
    simp only [map_sub,map_mul,q y ys,u y ys]
    ring
  have w:=noQuad guard none r
    ((ds (dm pc.1 tc.2.1) (dm tc.1 pc.2.1)).trans (by omega))
    ((ds (dm pc.1 tc.2.2.1) (dm tc.1 pc.2.2.1)).trans (by omega))
    ((ds (dm pc.1 tc.2.2.2) (dm tc.1 pc.2.2.2)).trans (by omega))
  exact ⟨sub_eq_zero.mp w.1,sub_eq_zero.mp w.2⟩

omit [CharP K 2] in
theorem single (guard:lock h d s n) (none:¬quad h d s n)
    (q:p.holds h d s) (pc:p.cap n) (t:Block K) (u:t.holds h d s) (tc:t.cap n)
    {y:E} (ys:y∈s) (e:V(y) (p.a*p.discr)≠0) (v:t.d₁ h d y=0) :
    V(y) t.a=0 ∧ V(y) t.b=0 := by
  rw [map_mul,p.dde q ys] at e
  have an := left_ne_zero_of_mul e
  have dn := left_ne_zero_of_mul (right_ne_zero_of_mul e)
  have w:=p.matching guard none q pc t u tc
  have z : V(y) t.a*p.d₁ h d y=V(y) p.a*t.d₁ h d y := by
    have e:=congrArg (V(y)) w.2
    rw [map_mul,map_mul] at e
    unfold d₁
    linear_combination -e
  rw [v,mul_zero] at z
  have d0:=(mul_eq_zero.mp z).resolve_right dn
  have g:=congrArg (V(y)) w.1
  rw [map_mul,map_mul,d0,zero_mul] at g
  exact ⟨d0,(mul_eq_zero.mp g).resolve_left an⟩

end Block

end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K : Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d : Hasse (FractionRing K[X])}
variable (N : Native (F:=K) d)

open Jet51
variable {h f A B g Γ R : BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

section
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

open Block
variable {s : Finset (FractionRing K[X])} {n m k j i l : ℕ}

theorem twoRankWitness (t r:Finset E) (p:∀y:E,y∈t→ Packet K M k)
    (q:∀y:E,y∈r→ Packet K M j)
    (room:t.card*k+r.card*j< finrank K M) :
    ∃u:M,u≠0 ∧ (∀y:E,∀hy:y∈t,(p y hy).pull u=0) ∧
      (∀y:E,∀hy:y∈r,(q y hy).pull u=0) := by
  let L : M→ₗ[K] ((y:t)→ Fin k→ K) := LinearMap.pi (fun y:t=>(p y.val y.prop).obs)
  let R : M→ₗ[K] ((y:r)→ Fin j→ K) := LinearMap.pi (fun y:r=>(q y.val y.prop).obs)
  have f : finrank K (((y:t)→ Fin k→ K) × ((y:r)→ Fin j→ K))=t.card*k+r.card*j := by
    simp [Module.finrank_prod,Module.finrank_pi_fintype]
  have low : (L.prod R).ker≠⊥:=LinearMap.ker_ne_bot_of_finrank_lt (f.trans_lt room)
  obtain ⟨u,hu,un⟩:=Submodule.exists_mem_ne_zero_of_ne_bot low
  have a:L u=0:=congrArg Prod.fst (LinearMap.mem_ker.mp hu)
  have b:R u=0:=congrArg Prod.snd (LinearMap.mem_ker.mp hu)
  exact ⟨u,un,fun y hy=>(p y hy).zero (congrFun a (⟨y,hy⟩:t)),
    fun y hy=>(q y hy).zero (congrFun b (⟨y,hy⟩:r))⟩

omit [CharP K 2] in
theorem blockZero (guard:lock h d s n) (many : n< s.card) (t:Block K)
    (q:t.holds h d s) (tc:t.cap n) (a:t.a=0) (b:t.b=0) :
    t.c=0 ∧ t.e=0 := by
  have c := (guard s (Finset.Subset.refl _) (by omega) _ _ _ (t.drop q a)
    (tc.2.1.trans (by omega)) (tc.2.2.1.trans (by omega)) (tc.2.2.2.trans (by omega))).mp b
  refine ⟨c,sep (tc.2.2.2.trans_lt many) ?_⟩
  intro y ys
  simp only [q y ys,a,b,c,map_zero,zero_mul,add_zero]

theorem guardTests (guard:lock h d s n) (many : n< s.card) (P:M→ Block K)
    (inj : ∀u,(P u).a=0→(P u).b=0→(P u).c=0→(P u).e=0→ u=0)
    (q:∀u,(P u).holds h d s) (tc:∀u,(P u).cap n) (room:0< finrank K M) :
    ∃ U:BiPoly K,U≠0 ∧ U.natDegree≤4*n ∧
      ∀y∈s,V(y) U≠0→∀u,(P u).d₁ h d y=0 →
        ((P u).d₂ h d y=0→ V(y) (P u).a=0) ∧ (V(y) (P u).a=0→ V(y) (P u).b=0) := by
  by_cases yes:quad h d s n
  · obtain ⟨A,B,C,an,bn,r,ac,bc,cc⟩:=yes
    refine ⟨A*B,mul_ne_zero an bn,(dm ac bc).trans (by omega),?_⟩
    intro y ys e u d1
    rw [map_mul] at e
    exact (P u).test r ((P u).noRest guard (q u) (tc u) r ac bc cc) ys
      (left_ne_zero_of_mul e) (right_ne_zero_of_mul e) d1
  obtain ⟨w,wn⟩:=Module.finrank_pos_iff_exists_ne_zero.mp room
  have pa:(P w).a≠0:=by
    intro z
    have r:=(P w).drop (q w) z
    have j:=noQuad guard yes r ((tc w).2.1.trans (by omega))
      ((tc w).2.2.1.trans (by omega)) ((tc w).2.2.2.trans (by omega))
    have v:=blockZero guard many (P w) (q w) (tc w) z j.1
    exact wn (inj w z j.1 v.1 v.2)
  have e:=(P w).clearFirst guard (q w) (tc w) pa
  refine ⟨(P w).a*(P w).discr,mul_ne_zero pa e,
    (dm (tc w).1 ((P w).dc (tc w))).trans (by omega),?_⟩
  intro y ys j u d1
  have z:=(P w).single guard yes (q w) (tc w) (P u) (q u) (tc u) ys j d1
  exact ⟨fun _=>z.1,fun _=>z.2⟩

end
section
open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

open Block
variable {s : Finset (FractionRing K[X])} {n m k j i l : ℕ}

include N in
theorem recoveredByCubic (p:Plane51 h f) (hn:h≠0)
    (root : ∀ a : K[X],a.derivative=0 → ∃ z,a=z^2)
    (hm:h.natDegree≤ m) (fm:f.natDegree≤ m)
    (s:Finset E) (many : 2*(40*n+63*m)< s.card) (extra:l+4*n< s.card) (il:i≤ l)
    (dy : ∀y∈s,V(y) f=V(y) h*d.d1 y)
    (P:M→ Block K)
    (inj : ∀u,(P u).a=0→(P u).b=0→(P u).c=0→(P u).e=0→ u=0)
    (q:∀u,(P u).holds h d s) (tc:∀u,(P u).cap n)
    (ac:∀u,(P u).a.natDegree≤ i) (bc:∀u,(P u).b.natDegree≤ l)
    (d1:∀y:E,∀_hy:y∈s, ∃ t:Packet K M k, ∀u,t.pull u=0→(P u).d₁ h d y=0)
    (d2:∀y:E,∀_hy:y∈s, ∃ t:Packet K M j, ∀u,t.pull u=0→(P u).d₂ h d y=0)
    (room:(l+1)*k+(i+1)*j< finrank K M) :
    ∃ T:Finset E,T⊆s ∧ s.card≤2*T.card ∧
      ∃F g:BiPoly K,Recovered d h f F g (10*n+12*m) T := by
  by_contra no
  have guard : lock h d s n:=by
    intro t ts big A B C r ca cb cc
    have cl:=quadratic N p hn root hm fm t (by omega : 8*(5*n)+63*m< t.card)
      (fun y hy=>dy y (ts hy)) r ca cb cc
    rw [show 2*(5*n)+12*m=10*n+12*m by omega] at cl
    constructor
    · intro a
      by_contra b
      exact no ⟨t,ts,big,cl (.inl ⟨a,b⟩)⟩
    · intro b
      by_contra a
      exact no ⟨t,ts,big,cl (.inr (.inl ⟨b,a⟩))⟩
  obtain ⟨U,un,uc,test⟩:=guardTests guard (by omega) P inj q tc (by omega)
  let zeros:=s.filter (fun y=>V(y) U=0)
  have zcnt:zeros.card≤4*n:=by
    by_contra! h
    exact un (sep (uc.trans_lt h) (fun y hy=>(Finset.mem_filter.mp hy).2))
  have big:l+1≤(s\zeros).card:=by
    have hs:zeros⊆s:=Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset hs]
    omega
  obtain ⟨t,ts,tl⟩:=Finset.exists_subset_card_eq big
  obtain ⟨r,rt,ri⟩:=Finset.exists_subset_card_eq (by omega : i+1≤ t.card)
  have ys {y:E} (hy:y∈t) := (Finset.mem_sdiff.mp (ts hy)).1
  have nz {y:E} (hy:y∈t):V(y) U≠0 :=
    fun z=>(Finset.mem_sdiff.mp (ts hy)).2 (Finset.mem_filter.mpr ⟨ys hy,z⟩)
  choose e1 hp1 using (fun (y:E) (hy:y∈t)=>d1 y (ys hy))
  choose e2 hp2 using (fun (y:E) (hy:y∈r)=>d2 y (ys (rt hy)))
  obtain ⟨u,nn,h1,h2⟩:=twoRankWitness t r e1 e2 (by rwa [tl,ri])
  have both (y:E) (hy:y∈t) := test y (ys hy) (nz hy) u (hp1 y hy u (h1 y hy))
  have a:(P u).a=0:=by
    apply sep (c:=r) ((ac u).trans_lt (by omega))
    intro y hy
    exact (both y (rt hy)).1 (hp2 y hy u (h2 y hy))
  have b:(P u).b=0:=by
    apply sep (c:=t) ((bc u).trans_lt (by omega))
    intro y hy
    exact (both y hy).2 (by rw [a,map_zero])
  have z:=blockZero guard (by omega) (P u) (q u) (tc u) a b
  exact nn (inj u a b z.1 z.2)

end
section
def R51 (h f:BiPoly K) := C X*(f+X*dXBi h)+X*h
def S51 (h f:BiPoly K) := J51 h f (R51 h f)+(dXBi h)^2*R51 h f
def value51 (h f:BiPoly K) (d:Hasse E) (y:E) := Z h d y+V(y) (S51 h f)

theorem grad (p:Plane51 h f) : dXBi (R51 h f)=f ∧ (R51 h f).derivative=h := by
  constructor
  · simp only [R51,dXBi_add,dXBi_mul,dxC,derivative_X,dxX,p.fx,dx2,map_one,
      zero_mul,mul_zero,zero_add,add_zero,one_mul,add_assoc]
    rw [CharTwo.add_self_eq_zero,add_zero]
  · have e : (dXBi h).derivative=0:=by rw [←dxy,p.hy,dxzero]
    simp only [R51,derivative_C,map_add,derivative_mul,p.fy,e,derivative_X,p.hy,zero_mul,
      mul_zero,zero_add,one_mul,add_zero,CharTwo.add_self_eq_zero]

theorem closed (p:Plane51 h f) : D51 h f (R51 h f)=0 := by
  rw [D51,(grad p).1,(grad p).2,mul_comm f h,CharTwo.add_self_eq_zero]

include N in
theorem evFirst (p:Plane51 h f) (y:E) (dy:V(y) f=V(y) h*d.d1 y) :
    d.d1 (V(y) (R51 h f))=0 := by
  rw [(chain N y _).1,(grad p).1,(grad p).2,dy,mul_comm,CharTwo.add_self_eq_zero]

include N in
theorem evSecond (p:Plane51 h f) (y:E) (dy:V(y) f=V(y) h*d.d1 y) :
    value51 h f d y =
      V(y) h^2*d.d2 (V(y) (R51 h f)) + V(y) (dXBi h)^2*V(y) (R51 h f) := by
  have e:=evJ N y dy (R51 h f)
  rw [(grad p).2] at e
  rw [value51,S51,Z,map_add,map_mul,map_pow]
  linear_combination e

include N in
theorem evFlat (p:Plane51 h f) (y:E) (dy:V(y) f=V(y) h*d.d1 y) :
    d.d1 (value51 h f d y)=0 := by
  rw [evSecond N p y dy,map_add,d.m1,d.m1,(iter N _).2.2,evFirst N p y dy,
    d.sq1,d.sq1,map_zero,mul_zero,zero_mul,mul_zero,zero_mul,add_zero,add_zero]

end
section
open Module
variable {M:Type} [AddCommGroup M] [Module K M]
omit [CharP K 2] in
theorem mulScalar (a:K) (B:BiPoly K) : a • B = C (C a)*B := by
  apply AddMonoidAlgebra.ext;apply Finsupp.ext;intro i
  rw [AddMonoidAlgebra.coeff_smul_apply,coeff_C_mul,smul_eq_C_mul]

include N in
theorem pack {k:ℕ} (y z:E) (zn:z≠0)
    (B:M→ₗ[K] BiPoly K)
    (df:∀u,d.d1 (V(y) (B u))=0)
    (cap:∀u,∃G:K[X],G.natDegree<2*k ∧ φ G=z^2*V(y) (B u)) :
    ∃ q:Packet K M k, ∀u,q.pull u=0→ V(y) (B u)=0 := by
  choose G ht eq using cap
  have inj := IsFractionRing.injective K[X] E
  let L : M→ₗ[K] K[X]:={
    toFun :=G
    map_add':=by
      intro a b
      apply inj
      simp only [eq,map_add,mul_add]
    map_smul':=by
      intro a b
      apply inj
      rw [eq,map_smul,mulScalar,smul_eq_C_mul,map_mul,map_mul,eq,evC]
      rw [RingHom.id_apply,mul_left_comm]
  }
  have nd (u:M) : (L u).derivative=0:=by
    apply inj
    have e:=congrArg d.d1 (eq u)
    rw [N.map1,hasseDeriv_one,d.m1,d.sq1,df,mul_zero,zero_mul,add_zero] at e
    rw [map_zero]
    exact e
  refine ⟨⟨L,ht,nd⟩,?_⟩
  intro u hu
  change G u=0 at hu
  have e:=eq u
  rw [hu,map_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero 2 zn)

end
section
open Module
variable {M:Type} [AddCommGroup M] [Module K M]
include N in
theorem packValue {k:ℕ} (z:E) (zn:z≠0)
    (B:M→ E)
    (add:∀u v,B (u+v)=B u+B v) (sm:∀(a:K) u,B (a•u)=φ (C a)*B u)
    (df:∀u,d.d1 (B u)=0)
    (cap:∀u,∃G:K[X],G.natDegree<2*k ∧ φ G=z^2*B u) :
    ∃ q:Packet K M k, ∀u,q.pull u=0→ B u=0 := by
  choose G ht eq using cap
  have inj := IsFractionRing.injective K[X] E
  let L : M→ₗ[K] K[X]:={
    toFun :=G
    map_add':=by
      intro a b
      apply inj
      simp only [eq,add,map_add,mul_add]
    map_smul':=by
      intro a b
      apply inj
      rw [eq,sm,smul_eq_C_mul,map_mul,eq,RingHom.id_apply,mul_left_comm]
  }
  have nd (u:M) : (L u).derivative=0:=by
    apply inj
    have e:=congrArg d.d1 (eq u)
    rw [N.map1,hasseDeriv_one,d.m1,d.sq1,df,mul_zero,zero_mul,add_zero] at e
    rw [map_zero]
    exact e
  refine ⟨⟨L,ht,nd⟩,?_⟩
  intro u hu
  change G u=0 at hu
  have e:=eq u
  rw [hu,map_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero 2 zn)

include N in
theorem packetValue {k:ℕ} (kp:0< k) (B:M→ E)
    (add:∀u v,B (u+v)=B u+B v) (sm:∀(a:K) u,B (a•u)=φ (C a)*B u)
    (df:∀u,d.d1 (B u)=0)
    (P T:K[X]) (pn:P≠0) (tn:T≠0)
    (cap:∀u,∃G:K[X],G.natDegree<2*(k+T.natDegree) ∧ T^2∣G ∧
        φ G=φ P^2*B u) :
    ∃ q:Packet K M k, ∀u,q.pull u=0→ B u=0 := by
  have inj := IsFractionRing.injective K[X] E
  have pp := (_root_.map_ne_zero_iff φ inj).mpr pn
  have tt := (_root_.map_ne_zero_iff φ inj).mpr tn
  refine packValue N (φ P/φ T) (div_ne_zero pp tt) B add sm df ?_
  · intro u
    obtain ⟨G,ht,⟨H,rfl⟩,eq⟩:=cap u
    by_cases hn:H=0
    · have e:=eq
      rw [hn,mul_zero,map_zero] at e
      have z:B u=0:=(mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero 2 pp)
      refine ⟨0,?_,by rw [map_zero,z,mul_zero]⟩
      rw [natDegree_zero];omega
    rw [natDegree_mul (pow_ne_zero 2 tn) hn,natDegree_pow] at ht
    refine ⟨H,by omega,?_⟩
    rw [map_mul,map_pow] at eq
    rw [div_pow,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero 2 tt),mul_comm]
    exact eq

def paid {M:Type} (k:ℕ) (Q:M→ FractionRing K[X]) :=
  ∃P T:K[X],P≠0 ∧ T≠0 ∧ ∀u,∃G:K[X],G.natDegree<2*(k+T.natDegree) ∧
    T^2∣G ∧ φ G=φ P^2*Q u

include N in
theorem packetPair {k:ℕ} (kp:0< k) (y z:E)
    (dy:V(y) f=V(y) h*d.d1 y) (ny:V(y) h≠0) (dz:d.d1 z=0)
    (A B:M→ₗ[K] BiPoly K) (da:∀u,D51 h f (A u)=0) (db:∀u,D51 h f (B u)=0)
    (pay:paid k (fun u=>V(y) (A u)+V(y) (B u)*z)) :
    ∃ q:Packet K M k, ∀u,q.pull u=0→ V(y) (A u)+V(y) (B u)*z=0 := by
  obtain ⟨P,T,pn,tn,cap⟩:=pay
  refine packetValue N kp (fun u=>V(y) (A u)+V(y) (B u)*z) ?_ ?_ ?_ P T pn tn cap
  · intro a b
    simp only [map_add,add_mul];ring
  · intro a u
    simp only [map_smul,mulScalar,map_mul,evC];ring
  · intro u
    have e (U:BiPoly K) (en:D51 h f U=0) : d.d1 (V(y) U)=0:=by
      apply mul_left_cancel₀ ny
      rw [←evD N y dy,en,map_zero,mul_zero]
    rw [map_add,d.m1,e _ (da u),e _ (db u),dz,zero_mul,mul_zero,add_zero,add_zero]

end
end Sections51
end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K : Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d : Hasse (FractionRing K[X])}
variable (N : Native (F:=K) d)

open Jet51
variable {h f A B g Γ R : BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

open Block
variable {s : Finset (FractionRing K[X])} {n m k j i l : ℕ}

structure Four (K:Type) [Field K] (M:Type) [AddCommGroup M] [Module K M] where
  a : M→ₗ[K] BiPoly K
  b : M→ₗ[K] BiPoly K
  c : M→ₗ[K] BiPoly K
  e : M→ₗ[K] BiPoly K

namespace Four
variable (F:Four K M)
def shift (S:BiPoly K) (u:M) : Block K :=
  ⟨F.a u,F.b u+F.a u*S,F.c u+F.a u*S^2,F.e u+F.c u*S+F.b u*S^2+F.a u*S^3⟩

def out (y X:E) (u:M) := V(y) (F.a u)*X^3+V(y) (F.b u)*X^2+V(y) (F.c u)*X+V(y) (F.e u)
def one (y X:E) (u:M) := V(y) (F.c u)+V(y) (F.a u)*X^2
def two (y X:E) (u:M) := V(y) (F.b u)+V(y) (F.a u)*X

omit [FiniteDimensional K M] in
theorem ok (u:M) (q:∀y∈s,F.out y (value51 h f d y) u=0) :
    (F.shift (S51 h f) u).holds h d s := by
  intro y ys
  have e:=q y ys
  simp only [shift,map_add,map_mul,map_pow]
  unfold out value51 at e
  generalize V(y) (S51 h f)=S at *
  generalize Z h d y=z at *
  generalize V(y) (F.a u)=a at *
  generalize V(y) (F.b u)=b at *
  generalize V(y) (F.c u)=c at *
  linear_combination e - (a*z^3+2*a*S*z^2+2*a*S^2*z+b*z^2+b*S*z+c*z)*
    CharTwo.two_eq_zero (R:=E)

omit [FiniteDimensional K M] in
theorem dOne (y:E) (u:M) :
    (F.shift (S51 h f) u).d₁ h d y=F.one y (value51 h f d y) u := by
  simp only [shift,Block.d₁,value51,one,map_add,map_mul,map_pow,CharTwo.add_sq];ring

omit [CharP K 2] [FiniteDimensional K M] in
theorem dTwo (y:E) (u:M) :
    (F.shift (S51 h f) u).d₂ h d y=F.two y (value51 h f d y) u := by
  simp only [shift,Block.d₂,value51,two,map_add,map_mul];ring

def faithful := ∀u,F.a u=0→ F.b u=0→ F.c u=0→ F.e u=0→ u=0
def flat (h f:BiPoly K) := ∀u,D51 h f (F.a u)=0 ∧ D51 h f (F.b u)=0 ∧ D51 h f (F.c u)=0

omit [CharP K 2] [FiniteDimensional K M] in
theorem shiftInj (S:BiPoly K) (inj:F.faithful) (u:M)
    (a:(F.shift S u).a=0) (b:(F.shift S u).b=0) (c:(F.shift S u).c=0)
    (e:(F.shift S u).e=0) : u=0 := by
  change F.a u=0 at a
  simp only [shift,a,zero_mul,add_zero] at b c
  simp only [shift,a,b,c,zero_mul,add_zero] at e
  exact inj u a b c e

end Four

end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K : Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d : Hasse (FractionRing K[X])}
variable (N : Native (F:=K) d)

open Jet51
variable {h f A B g Γ R : BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Grove

def Budget (K:Type) [Field K] {M:Type} [AddCommGroup M] [Module K M] (n:ℕ) (P:M→ Prop) :=
  ∃ U:Submodule K M, finrank K M≤ finrank K U+n ∧ ∀ u∈U,P u

namespace Budget
variable {i j:ℕ} {P Q:M→ Prop}
omit [CharP K 2] [FiniteDimensional K M] in
theorem map (p:Budget K i P) (h:∀u,P u→ Q u) : Budget K i Q := by
  obtain ⟨U,a,b⟩:=p
  exact ⟨U,a,fun u hu=>h u (b u hu)⟩

omit [CharP K 2] [FiniteDimensional K M] in
theorem free (h:∀u,P u) : Budget K 0 P := by
  exact ⟨⊤,by simp,fun u _=>h u⟩

omit [CharP K 2] in
theorem add (p:Budget K i P) (q:Budget K j Q) :
    Budget K (i+j) (fun u=>P u ∧ Q u) := by
  obtain ⟨U,a,b⟩:=p
  obtain ⟨W,c,e⟩:=q
  have:=Submodule.finrank_sup_add_finrank_inf_eq U W
  have h:=(U⊔W).finrank_le
  exact ⟨U⊓W,by omega,fun u hu=>⟨b u hu.1,e u hu.2⟩⟩

omit [CharP K 2] in
theorem all {I:Type} {p:I→ M→ Prop} {n:I→ℕ} (s:Finset I) (h:∀i∈s,Budget K (n i) (p i)) :
    Budget K (∑i∈s,n i) (fun u=>∀i∈s,p i u) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact free (by simp)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine ((h i (Finset.mem_insert_self _ _)).add (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj)))).map ?_
    intro u hu j hj
    rcases Finset.mem_insert.mp hj with rfl|v
    · exact hu.1
    exact hu.2 j v

omit [CharP K 2] in
theorem tests (J:Type) [Fintype J] (f:J→ M→ₗ[K] K) :
    Budget K (Fintype.card J) (fun u=>∀j,f j u=0) := by
  let L:=LinearMap.pi f
  have h:=L.range.finrank_le
  rw [Module.finrank_pi] at h
  have e:=L.finrank_range_add_finrank_ker
  exact ⟨L.ker,by omega,fun u hu j=>congrFun (LinearMap.mem_ker.mp hu) j⟩
end Budget

def tri (d:ℕ) := d*(d+1)/2

theorem triEq (d:ℕ) : (∑i∈Finset.range d,(d-i))=tri d := by
  have z : (∑i∈Finset.range d,(d-i))+(∑i∈Finset.range d,i)=d*d:=by
    rw [←Finset.sum_add_distrib,Finset.sum_congr rfl
      (fun i h=>Nat.sub_add_cancel (Finset.mem_range.mp h).le),Finset.sum_const,
      Finset.card_range,smul_eq_mul]
  have e:=Finset.sum_range_id_mul_two d
  have q : d*(d-1)+d=d*d:=by
    cases d
    · simp
    · simp only [Nat.add_sub_cancel]
      ring
  unfold tri
  rw [mul_add,mul_one]
  omega

end Grove

end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Darboux51
open Polynomial
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
variable {K : Type} [Field K] [CharP K 2]
noncomputable section

open B6401ContactKerD

open FifthJet
namespace Sections51
local notation "E" => FractionRing K[X]
local notation "φ" => algebraMap K[X] E
variable {d : Hasse (FractionRing K[X])}
variable (N : Native (F:=K) d)

open Jet51
variable {h f A B g Γ R : BiPoly K}
local notation "V("p")" => eval₂RingHom φ p

open Module
variable {M:Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]

namespace Grove

def chart (P:K[X]) (k:ℕ) : BiPoly K→ₗ[K] BiPoly K where
  toFun :=fun A=>A.comp (C P+C (X^k)*X)
  map_add':=fun _ _=>add_comp
  map_smul':=fun a b=>smul_comp a b _

omit [CharP K 2] in
theorem chartApply (P:K[X]) (k:ℕ) (A:BiPoly K) :
    chart P k A=A.comp (C P+C (X^k)*X) := rfl
omit [CharP K 2] in
theorem chartMul (P:K[X]) (k:ℕ) (A B:BiPoly K) :
    chart P k (A*B)=chart P k A*chart P k B := mul_comp _ _ _
omit [CharP K 2] in
theorem chartPow (P:K[X]) (k:ℕ) (A:BiPoly K) (n:ℕ) :
    chart P k (A^n)=(chart P k A)^n := pow_comp _ _ _

omit [CharP K 2] in
theorem scaled (A:BiPoly K) (p:K[X]) (i:ℕ) :
    (A.comp (C p*X)).coeff i=p^i*A.coeff i := by
  induction A using Polynomial.induction_on' with
  | add A B h g =>rw [add_comp,coeff_add,h,g,coeff_add,mul_add]
  | monomial j a =>
    rw [←C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,mul_pow,←map_pow,
      ←mul_assoc,←map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split_ifs with h
    · subst j;ring
    · rw [mul_zero]

omit [CharP K 2] in
theorem chartStep (A:BiPoly K) (P:K[X]) (k i:ℕ) :
    (chart P (k+1) A).coeff i=X^i*(chart P k A).coeff i := by
  rw [←scaled,chartApply,chartApply,comp_assoc,add_comp,C_comp,mul_comp,C_comp,X_comp,
    pow_succ,map_mul,mul_assoc]

def order (P:K[X]) (k d:ℕ) (A:BiPoly K) := C (X^d)∣chart P k A
def sees (P:K[X]) (k d:ℕ) (A:BiPoly K) := order P k (2*d) A

omit [CharP K 2] in
theorem order_iff (P:K[X]) (k d:ℕ) (A:BiPoly K) :
    order P k d A ↔ ∀i,X^d∣(chart P k A).coeff i := C_dvd_iff_dvd_coeff _ _

omit [CharP K 2] in
theorem rebase (P Q:K[X]) (k d:ℕ) (A:BiPoly K) (share:X^k∣Q-P) :
    order P k d A → order Q k d A := by
  obtain ⟨z,eq⟩:=share
  rintro ⟨w,e⟩
  refine ⟨w.comp (C z+X),?_⟩
  have t:=congrArg (fun q:BiPoly K=>q.comp (C z+X)) e
  rw [mul_comp,C_comp,chartApply,comp_assoc,add_comp,C_comp,mul_comp,C_comp,X_comp,
    mul_add,←add_assoc,←map_mul,←map_add,←eq,add_sub_cancel] at t
  exact t

end Grove

end Sections51

end
end ProximityPrize.SubmissionBinaryLower.Darboux51
end
