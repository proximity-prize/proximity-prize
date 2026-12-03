import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgePairComparison
set_option Elab.async false

-- merge9 module CP_EarlyJoinBridgePairRules
section Merged_CP_EarlyJoinBridgePairRules

set_option Elab.async false

namespace Checkpoint.EarlyJoinBridgeRectOps
theorem axis_seed (P : K1_14.Jet) (z : Fin 2) :
    Research6966.PadeNativeQuotient.axis P z ≤ K1_14_2_2_2_1.seedDegree P :=
  (Research6966.PadeNativeQuotient.axis_le ..).mpr (fun j i =>
    (MvPolynomial.degreeOf_le_totalDegree ..).trans
      ((K1_14_2_2_2_1.seedDegree_le P _).mp le_rfl j i))
end Checkpoint.EarlyJoinBridgeRectOps

section Z6969Source2543
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeRectangularDegree
noncomputable section
open MvPolynomial Finset Filter Module Checkpoint.MidJoinStockWords.BoxEmbedding
open scoped BigOperators Classical

def mixed (v w:Fin 3→ℕ) := v 0*w 1*w 2+v 1*w 0*w 2+v 2*w 0*w 1

private theorem loss (x y z a b c:ℕ) (ha:a≤x) (hb:b≤y) (hc:c≤z) :
    x*y*z ≤ (x-a)*(y-b)*(z-c) + (a*y*z+b*x*z+c*x*y) := by
  obtain ⟨x,rfl⟩:=Nat.exists_eq_add_of_le ha
  obtain ⟨y,rfl⟩:=Nat.exists_eq_add_of_le hb
  obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le hc
  simp only [Nat.add_sub_cancel_left]
  nlinarith only [Nat.zero_le (a*b*c),Nat.zero_le (a*b*z),Nat.zero_le (a*c*y),Nat.zero_le (b*c*x)]

/-- The exact three-axis leading coefficient, also for a reducible
hypersurface and in positive characteristic. -/
theorem hypersurface {F:Type*} [Field F] (H:MvPolynomial (Fin 3) F) (hn:H≠0)
    (v w:Fin 3→ℕ) (hw:∀ i,0<w i) (hv:∀ i,H.degreeOf i≤v i) :
    affineDegree ((Ideal.span {H}).comap (monomialMap F (exps w))) ≤ ((2*mixed v w:ℕ):ℚ) := by
  let J:Ideal (MvPolynomial (Fin 3) F):=Ideal.span {H}
  let K:=J.comap (monomialMap F (exps w))
  by_cases ht:J=⊤
  · change affineDegree (J.comap _)≤_
    rw [ht,Ideal.comap_top,affineDegree_top]
    positivity
  have dims : (affineHilbertPolynomial K).natDegree=2 := by
    have hbase:=natDegree_affineHilbertPolynomial_span_singleton_add_one hn ht
    have dim:=natDegree_affineHilbertPolynomial_comap_of_surjective
      (monomialMap F (exps w)) (monomialMap_surjective (R:=F) (singles hw)) J
    simp only [Nat.card_eq_fintype_card,Fintype.card_fin] at hbase
    exact dim.trans (by change _=2;change (affineHilbertPolynomial J).natDegree+1=3 at hbase;omega)
  let c₁:ℕ:=v 0*(w 1+w 2)+v 1*(w 0+w 2)+v 2*(w 0+w 1)
  let c₀:ℕ:=v 0+v 1+v 2
  let P:Polynomial ℚ:=Polynomial.monomial 2 (mixed v w:ℚ)+Polynomial.monomial 1 (c₁:ℚ)+Polynomial.C (c₀:ℚ)
  have pd:P.natDegree≤2:=by dsimp [P];compute_degree
  have coeff:P.coeff 2=(mixed v w:ℕ):=by simp [P]
  have result:=affineDegree_le_of_eventually_affineHilbertFunction_le dims pd (R:=P) (by
    filter_upwards [eventually_ge_atTop (v 0+v 1+v 2)] with N hN
    let cap:=fun j=>w j*N
    have room (j):v j≤cap j:=by
      apply le_trans _ (Nat.le_mul_of_pos_left N (hw j))
      fin_cases j <;> dsimp <;> omega
    have ranked:=hilbert_le J w N
    have diff:=box_difference H hn v cap hv room
    have budget:=loss (cap 0+1) (cap 1+1) (cap 2+1) (v 0) (v 1) (v 2)
      ((room 0).trans (Nat.le_succ _)) ((room 1).trans (Nat.le_succ _)) ((room 2).trans (Nat.le_succ _))
    have reset (i):cap i+1-v i=cap i-v i+1 := by have:=room i;omega
    simp only [Fin.prod_univ_three] at diff
    simp only [reset] at budget
    change affineHilbertFunction K N≤_ at ranked
    change finrank F (imageRect J cap)+_≤_ at diff
    have size:affineHilbertFunction K N≤
        v 0*(cap 1+1)*(cap 2+1)+v 1*(cap 0+1)*(cap 2+1)+v 2*(cap 0+1)*(cap 1+1) := by
      change _≤finrank F (imageRect J cap) at ranked
      omega
    apply (show (affineHilbertFunction K N:ℚ)≤
      ((v 0*(cap 1+1)*(cap 2+1)+v 1*(cap 0+1)*(cap 2+1)+v 2*(cap 0+1)*(cap 1+1):ℕ):ℚ)
      from Nat.cast_le.mpr size).trans_eq
    simp only [P,Polynomial.eval_add,Polynomial.eval_monomial,Polynomial.eval_C]
    dsimp [cap,c₁,c₀,mixed]
    push_cast <;> ring)
  rw [coeff] at result
  simpa [Nat.factorial] using result

end
end Research6969.EarlyJoinBridgeRectangularDegree
end Z6969Source2543

section Z6969Source2544
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeRectangularRows
noncomputable section
open K1 (K I p node)
open K1_14 (FX atX)
open Research6966
open Research6966.NonlinearMarkRows (Eqn evaluate)
open Research6966.NonlinearMarkDegrees (cap)
open MvPolynomial Finset
open scoped Classical Differential
attribute [local instance] GenericPhysicalCentre.physical GenericPhysicalCentre.seeds
set_option maxRecDepth 6000

def sides (r:ℕ) (u:Fin 2→ℕ) : Fin 3→ℕ:=Fin.cons (α:=fun _:Fin 3=>ℕ) r u
def point (z:Fin 2→FX) (y:FX) : Fin 3→FX:=Fin.cons (α:=fun _:Fin 3=>FX) y z

theorem exists_cut (sites:Finset I) (recv:I→K) (d t:ℕ) (short:d≤sites.card+t)
    (tame:t<p) {r:ℕ} (rp:1≤r) (u:Fin 2→ℕ) (A B:Eqn (Fin 2) FX)
    (ay:A.natDegree≤r) (byDeg:B.natDegree≤r+1)
    (az:∀ j,cap (Pi.single j 1) (u j) A) (bz:∀ j,cap (Pi.single j 1) (u j) B) (i:I) :
    ∃ cut:MvPolynomial (Checkpoint.MidJoinStockWords.BoxEmbedding.exps (sides r u)) FX, cut.totalDegree≤max 1 (2*t) ∧
      ∀ (z:Fin 2→FX) (S:Polynomial K), (∀ j,Differential.deriv (z j)=0) → S.natDegree≤d →
        (∀ k∈sites,S.eval (node k)=recv k) →
        evaluate z (atX S) A * atX S.derivative = evaluate z (atX S) B →
        evaluate z (atX S) A ≠ 0 →
        (aeval (monomialPoint (Checkpoint.MidJoinStockWords.BoxEmbedding.exps (sides r u)) (point z (atX S))) cut=0 ↔
          S.eval (node i)=recv i) := by
  obtain ⟨Q,degree,axes,detect⟩:=ShortenedOdeRows.exists_test sites recv d t short tame rp A B ay byDeg i
  have sizes:=OdeSurfaceBridge.degrees Q ((2*t-1)*r+1) (fun j=>(2*t-1)*u j) degree
    (fun j=>axes _ _ (az j) (bz j))
  have bounds (k:Fin 3) : (OdeSurfaceBridge.coordinates Q).degreeOf k≤sides r u k*max 1 (2*t) := by
    apply (sizes k).trans
    refine Fin.cases ?_ (fun j=>?_) k
    · change (2*t-1)*r+1≤r*max 1 (2*t)
      cases t with
      | zero=>simpa using rp
      | succ n=>
        rw [max_eq_right (by omega:1≤2*(n+1)),Nat.mul_comm r]
        calc _ ≤ (2*(n+1)-1)*r+r := by omega
          _ = (2*(n+1))*r := by
            rw [←Nat.succ_mul]
            exact congrArg (fun k=>k*r) (by omega)
    · change (2*t-1)*u j≤u j*max 1 (2*t)
      exact (Nat.mul_le_mul_right _ ((Nat.sub_le ..).trans (le_max_right 1 (2*t)))).trans_eq (Nat.mul_comm ..)
  obtain ⟨cut,bound,eq⟩:=Checkpoint.MidJoinStockWords.BoxEmbedding.exists_lift (sides r u) (max 1 (2*t)) (OdeSurfaceBridge.coordinates Q) bounds
  refine ⟨cut,bound,?_⟩
  intro z S fixed deg common law regular
  rw [aeval_monomialPoint,eq]
  change MvPolynomial.eval (point z (atX S)) (OdeSurfaceBridge.coordinates Q)=0 ↔ _
  rw [show MvPolynomial.eval (point z (atX S)) (OdeSurfaceBridge.coordinates Q)=evaluate z (atX S) Q
    from OdeSurfaceBridge.read Q z (atX S)]
  exact detect z S fixed deg common law regular

end
end Research6969.EarlyJoinBridgeRectangularRows
end Z6969Source2544

section Z6969Source2545
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeRectangularSurface
noncomputable section
open K1 (K I p node)
open K1_14 (FX atX)
open Research6966
open Research6966.NonlinearMarkRows (Eqn evaluate)
open Research6966.NonlinearMarkDegrees (cap)
open Research6969.MarkedAdaptive (price)
open Research6969.EarlyJoinBridgeRectangularRows (sides point)
open MvPolynomial Finset
open scoped BigOperators Classical Differential
attribute [local instance] GenericPhysicalCentre.physical GenericPhysicalCentre.seeds
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

abbrev Coord (r:ℕ) (u:Fin 2→ℕ):=Checkpoint.MidJoinStockWords.BoxEmbedding.exps (sides r u)→FX

/-- Nonlinear marks with a different Taylor degree cap on each seed axis. -/
theorem count {r d agreement g:ℕ} (u v:Fin 2→ℕ) (rp:1≤r) (up:∀ i,0<u i)
    (dp:0<d) (gap:d<agreement) (possible:agreement≤Fintype.card I) (tame:d<p)
    (A B H:Eqn (Fin 2) FX) (ay:A.natDegree≤r) (byDeg:B.natDegree≤r+1)
    (az:∀ j,cap (Pi.single j 1) (u j) A) (bz:∀ j,cap (Pi.single j 1) (u j) B)
    (hn:H≠0) (hy:H.natDegree≤g) (hz:∀ j,cap (Pi.single j 1) (v j) H)
    (W:Finset (Coord r u)) (words:Coord r u→Polynomial K)
    (params:Coord r u→Fin 2→FX) (received:I→K)
    (original:∀ x∈W,x=monomialPoint (Checkpoint.MidJoinStockWords.BoxEmbedding.exps (sides r u))
      (point (params x) (atX (words x))))
    (distinct:Set.InjOn words (W:Set _)) (degree:∀ x∈W,(words x).natDegree≤d)
    (fixed:∀ x∈W,∀ j,Differential.deriv (params x j)=0)
    (law:∀ x∈W,evaluate (params x) (atX (words x)) A * atX (words x).derivative =
      evaluate (params x) (atX (words x)) B)
    (regular:∀ x∈W,evaluate (params x) (atX (words x)) A≠0)
    (surface:∀ x∈W,evaluate (params x) (atX (words x)) H=0)
    (enough:∀ x∈W,agreement≤(univ.filter (fun i=> (words x).eval (node i)=received i)).card) :
    (W.card:ℚ)≤((2*EarlyJoinBridgeRectangularDegree.mixed (sides g v) (sides r u):ℕ):ℚ)*
      price (Fintype.card I) d agreement^2 := by
  classical
  let w:=sides r u
  have hp:∀ j,0<w j:=Fin.cases rp up
  let topo:=monomialMap FX (Checkpoint.MidJoinStockWords.BoxEmbedding.exps w)
  let h:=OdeSurfaceBridge.coordinates H
  have hbound:=OdeSurfaceBridge.degrees H g v hy hz
  have nz:h≠0:=(map_ne_zero_iff _ (MvPolynomial.finSuccEquiv FX 2).symm.injective).mpr hn
  have tests:AdaptiveIncidence.Tests (ι:=I) W (price (Fintype.card I) d agreement) := by
    apply MarkedAdaptive.supplies_from_nodes dp gap W words received distinct degree enough
    intro sites t short td i
    obtain ⟨cut,bound,detect⟩:=EarlyJoinBridgeRectangularRows.exists_cut sites received d t short (td.trans_lt tame)
      rp u A B ay byDeg az bz i
    refine ⟨cut,bound,?_⟩
    intro x hx common
    have eq:=detect (params x) (words x) (fixed x hx) (degree x hx) common (law x hx) (regular x hx)
    rwa [←original x hx] at eq
  have one:1≤price (Fintype.card I) d agreement:=by
    rw [price,le_div_iff₀ (by exact_mod_cast dp.trans gap : (0:ℚ)<agreement),one_mul]
    exact_mod_cast (show agreement≤2*Fintype.card I*d from
      possible.trans ((Nat.le_mul_of_pos_left _ (by decide:0<2)).trans (Nat.le_mul_of_pos_right _ dp)))
  apply Checkpoint.MidJoinStockWords.EmbeddedCount.hypersurface topo (monomialMap_surjective (Checkpoint.MidJoinStockWords.BoxEmbedding.singles hp)) h nz
    (by simp : Nat.card (Fin 3)=2+1) (EarlyJoinBridgeRectangularDegree.hypersurface h nz _ w hp hbound) one W tests
  intro x hx f hf
  rw [original x hx,aeval_monomialPoint]
  have hzero:MvPolynomial.aeval (point (params x) (atX (words x))) h=0:=
    (OdeSurfaceBridge.read H ..).trans (surface x hx)
  have ideal:(Ideal.span {h})≤RingHom.ker (MvPolynomial.aeval (point (params x) (atX (words x)))) :=
    (Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr hzero)
  exact RingHom.mem_ker.mp (ideal hf)

end
end Research6969.EarlyJoinBridgeRectangularSurface
end Z6969Source2545

section Z6969Source2546
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeRectNative
noncomputable section
open K1 (I K p)
open K1_14 (FX atX)
open Research6966
open NonlinearMarkRows (evaluate Eqn)
open NonlinearMarkDegrees (cap)
open NativeSurfaceCount (label)
open EarlyJoinBridgeRectangularRows (sides point)
open MvPolynomial Finset
open scoped Classical Differential
attribute [local instance] GenericPhysicalCentre.physical GenericPhysicalCentre.seeds
set_option maxRecDepth 7000
set_option maxHeartbeats 1100000

/-- Regular marked words counted with separate positive bounds on the
two seed coordinates, for an arbitrary genuine retained equation. -/
theorem regular {u₀ del} {M:P1.ModelAt 33775 u₀ del} {Γ T:Finset K} (F:P1.FamilyAt 179720 M Γ) (sub:T⊆Γ)
    {r g d:ℕ} (U V:Fin 2→ℕ) (rp:0<r) (up:∀i,0<U i) (dp:0<d) (gap:d<179720) (tame:d<p)
    (A B H:Eqn (Fin 2) FX) (ay:A.natDegree≤r) (byDeg:B.natDegree≤r+1)
    (az:∀j i,(A.coeff i).degreeOf j≤U j) (bz:∀j i,(B.coeff i).degreeOf j≤U j)
    (hn:H≠0) (hy:H.natDegree≤g) (hz:∀j i,(H.coeff i).degreeOf j≤V j)
    (degree:∀z∈T,(F.scalar z).natDegree≤d)
    (laws:∀z∈T,let ev:=evaluate (label (M.label z)) (atX (F.scalar z))
      (ev A*atX (F.scalar z).derivative=ev B) ∧ ev A≠0 ∧ ev H=0) :
    (T.card:ℚ)≤((2*EarlyJoinBridgeRectangularDegree.mixed (sides g V) (sides r U):ℕ):ℚ)*
      MarkedAdaptive.price (Fintype.card I) d 179720^2 := by
  classical
  let encode (z:K):EarlyJoinBridgeRectangularSurface.Coord r U:=monomialPoint (Checkpoint.MidJoinStockWords.BoxEmbedding.exps (sides r U))
    (point (label (M.label z)) (atX (F.scalar z)))
  have positive (j):0<sides r U j:=Fin.cases rp up j
  have inj:Set.InjOn encode (T:Set K):=by
    intro x hx y hy same
    have eq:=monomialPoint_injective (Checkpoint.MidJoinStockWords.BoxEmbedding.singles positive) (show encode x=encode y from same)
    exact F.distinct (sub hx) (sub hy) (K1_14_3.scalar_atX_injective (congrFun eq 0))
  let S:=T.image encode
  let back (x:EarlyJoinBridgeRectangularSurface.Coord r U):K:=if h:x∈S then Classical.choose (mem_image.mp h) else 0
  have belongs (x) (hx:x∈S):back x∈T ∧ encode (back x)=x:=by
    dsimp [back];rw [dite_eq_left hx];exact Classical.choose_spec (mem_image.mp hx)
  have fit:179720≤Fintype.card I:=by rw [show Fintype.card I=262144 from Fintype.card_fin (2^18)];decide
  have count:=EarlyJoinBridgeRectangularSurface.count U V rp up dp gap fit tame A B H ay byDeg
    (fun j=>(OdeSurfaceBridge.axis_cap ..).mpr (az j)) (fun j=>(OdeSurfaceBridge.axis_cap ..).mpr (bz j))
    hn hy (fun j=>(OdeSurfaceBridge.axis_cap ..).mpr (hz j)) S (fun x=>F.scalar (back x))
    (fun x=>label (M.label (back x))) M.word (fun _ hx=>(belongs _ hx).2.symm) (by
      intro x hx y hy eq
      have same:=F.distinct (sub (belongs _ hx).1) (sub (belongs _ hy).1) eq
      exact (belongs _ hx).2.symm.trans ((congrArg encode same).trans (belongs _ hy).2))
    (fun _ hx=>degree _ (belongs _ hx).1) (fun _ _=>NativeSurfaceCount.label_fixed _)
    (fun _ hx=>(laws _ (belongs _ hx).1).1) (fun _ hx=>(laws _ (belongs _ hx).1).2.1)
    (fun _ hx=>(laws _ (belongs _ hx).1).2.2) (by
      intro x hx
      let m:=F.mark _ (sub (belongs x hx).1)
      refine m.bad.agreement.trans (card_le_card ?_)
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,m.scalar_hits i hi⟩)
  rwa [show S.card=T.card from card_image_of_injOn inj] at count

/-- Comparison with the integer ledger when the second Taylor seed is
absent. A genuine dependence of the retained equation on that seed pays
the entire plane charge with its positive degree in the missing axis. -/
theorem one_axis_price {t r u g v x y:ℕ} {R:ℚ} (zero:Prop) [Decidable zero] (nn:0≤R)
    (count:(t:ℚ) ≤ (if zero then ((g*u+r*v:ℕ):ℚ)*R else ((2*r*u:ℕ):ℚ)*R^2))
    (absent:¬zero→0<x) (bPrice yPrice:ℕ) (bs:R*u≤(bPrice:ℚ)) (ys:R*r≤(yPrice:ℚ)) (pad:0<y) :
    t≤2*g*bPrice*y+2*yPrice*(v*y+x*bPrice) := by
  have fromQ (h:(t:ℚ)≤((2*g*bPrice*y+2*yPrice*(v*y+x*bPrice):ℕ):ℚ)) :
      t≤2*g*bPrice*y+2*yPrice*(v*y+x*bPrice):=by exact_mod_cast h
  apply fromQ
  push_cast
  by_cases yes:zero
  · rw [ite_eq_left yes] at count
    have gb:=mul_le_mul_of_nonneg_left bs (Nat.cast_nonneg g: (0:ℚ)≤g)
    have vr:=mul_le_mul_of_nonneg_left ys (Nat.cast_nonneg v: (0:ℚ)≤v)
    have gn:g*bPrice≤2*g*bPrice*y:=by
      have b:g*bPrice≤(g*bPrice)*2:=Nat.le_mul_of_pos_right _ (by decide)
      calc _≤(g*bPrice)*2:=b
           _≤((g*bPrice)*2)*y:=Nat.le_mul_of_pos_right _ pad
           _=_:=by ring
    have vn:v*yPrice≤2*yPrice*(v*y+x*bPrice):=by
      have h:v≤v*y+x*bPrice := (Nat.le_mul_of_pos_right _ pad).trans (Nat.le_add_right ..)
      calc _=yPrice*v:=Nat.mul_comm ..
           _≤yPrice*(v*y+x*bPrice):=Nat.mul_le_mul_left _ h
           _≤2*yPrice*(v*y+x*bPrice):=Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide))
    have gnq:(g:ℚ)*bPrice≤2*g*bPrice*y:=by exact_mod_cast gn
    have vnq:(v:ℚ)*yPrice≤2*yPrice*(v*y+x*bPrice):=by exact_mod_cast vn
    push_cast at count
    linarith only [count,gb,vr,gnq,vnq]
  · rw [ite_eq_right yes] at count
    have prod:=mul_le_mul bs ys (mul_nonneg nn (Nat.cast_nonneg _)) (Nat.cast_nonneg bPrice)
    have q:2*yPrice*bPrice≤2*yPrice*(v*y+x*bPrice):=Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ (absent yes)).trans (Nat.le_add_left ..))
    have qq:(2:ℚ)*yPrice*bPrice≤2*yPrice*(v*y+x*bPrice):=by exact_mod_cast q
    push_cast at count
    nlinarith only [count,prod,qq,show (0:ℚ)≤2*g*bPrice*y by positivity]

end
end Research6969.EarlyJoinBridgeRectNative
end Z6969Source2546

section Z6969Source2547
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeRectWordPrice
noncomputable section
open K1 (K I p)
open K1_14 (Equation FX atX)
open K1_14_3 (SeedField)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open NonlinearMarkRows (evaluate)
open Checkpoint.MidJoinStockWords.Rates (seedWeight ordWeight)
open Finset Polynomial
open scoped Classical Differential
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

theorem ceil_sides (d u r:ℕ):
    MarkedAdaptive.price (Fintype.card I) d 179720*u≤(seedWeight d u:ℚ) ∧
    MarkedAdaptive.price (Fintype.card I) d 179720*r≤(ordWeight d r:ℚ):=by
  let R:=MarkedAdaptive.price (Fintype.card I) d 179720
  have x:=Nat.le_ceil (R*u)
  let ext:ℚ:=((Fintype.card I-d:ℕ):ℚ)/(179720-d:ℕ)
  have t:=Nat.le_ceil (R*r+ext)
  have en:0≤ext:=by dsimp [ext];positivity
  constructor
  · change R*u≤((⌈R*u⌉₊+4:ℕ):ℚ);push_cast;linarith
  · change R*r≤((⌈R*r+ext⌉₊+4:ℕ):ℚ);push_cast;linarith

private theorem round_area {t d r u s g v x:ℕ}
    (cost:(t:ℚ)≤((2*(g*u*s+v*r*s+x*r*u):ℕ):ℚ)*MarkedAdaptive.price (Fintype.card I) d 179720^2):
    t≤2*g*seedWeight d u*seedWeight d s+2*ordWeight d r*(v*seedWeight d s+x*seedWeight d u):=by
  let R:=MarkedAdaptive.price (Fintype.card I) d 179720
  have rn:0≤R:=by dsimp [R,MarkedAdaptive.price];positivity
  have ⟨ub,rb⟩:=ceil_sides d u r
  have sb:=(ceil_sides d s r).1
  change R*u≤_ at ub
  change R*r≤_ at rb
  change R*s≤_ at sb
  have xy:=mul_le_mul ub sb (by positivity) (Nat.cast_nonneg _)
  have ry:=mul_le_mul rb sb (by positivity) (Nat.cast_nonneg _)
  have rx:=mul_le_mul rb ub (by positivity) (Nat.cast_nonneg _)
  have x1:=mul_le_mul_of_nonneg_left xy (Nat.cast_nonneg g : (0:ℚ)≤g)
  have x2:=mul_le_mul_of_nonneg_left ry (Nat.cast_nonneg v : (0:ℚ)≤v)
  have x3:=mul_le_mul_of_nonneg_left rx (Nat.cast_nonneg x : (0:ℚ)≤x)
  push_cast at cost
  change (t:ℚ)≤2*(g*u*s+v*r*s+x*r*u)*R^2 at cost
  have upper:(t:ℚ)≤2*g*(seedWeight d u:ℚ)*seedWeight d s+2*(ordWeight d r:ℚ)*(v*(seedWeight d s:ℚ)+x*(seedWeight d u:ℚ)):=by
    linarith only [cost,x1,x2,x3]
  exact_mod_cast upper

theorem price {u₀ del} {M:P1.ModelAt 33775 u₀ del} {Γ T:Finset K} (F:P1.FamilyAt 179720 M Γ)
    (sub:T⊆Γ) {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (nonlinear:2≤G.graphDegree)
    {d u s:ℕ} (char:(2*G.graphDegree-1)*u<p)
    (total:∀j i,((N.poly.coeff j).coeff i).totalDegree≤u)
    (one:∀j i,((N.poly.coeff j).coeff i).degreeOf 1≤s)
    (phys:131071+M.overhead≤(d:ℤ)) (dp:0<d) (gap:d<179720) (tame:d<p)
    {H:Equation} (hn:H≠0) (laws:∀z∈T,Checkpoint.MidJoinStockWords.WordRates.law F N z) (surf:∀z∈T,Checkpoint.MidJoinStockWords.WordRates.ev F z H=0):
    T.card≤(2*G.graphDegree-1)*((p+1)*u)+2*H.natDegree*seedWeight d u*seedWeight d s+
      2*ordWeight d (G.graphDegree-1)*(K1_14_4.seedDegree H*seedWeight d s+KoalaRect.axisDegree H 1*seedWeight d u):=by
  classical
  let r:=G.graphDegree-1
  have rp:0<r:=by dsimp [r];omega
  have ref:0<seedWeight d s:=by unfold seedWeight;omega
  have rb:0<seedWeight d u:=by unfold seedWeight;omega
  have hc:=(K1_14_4.seedDegree_le_iff H _).mp le_rfl
  let V:=K1_14_4.seedDegree H
  let X₁:=KoalaRect.axisDegree H 1
  obtain ⟨S,part,good,fail⟩:=Checkpoint.MidJoinStockWords.WordRates.good F N gp total char laws
  have fit:179720≤Fintype.card I:=by rw [show Fintype.card I=262144 from Fintype.card_fin (2^18)];decide
  have deg z (hz:z∈S):(F.scalar z).natDegree≤d:=by
    rcases (F.mark z (sub (part hz))).scalar_degree with zero|h
    · simp [zero]
    · change ((F.scalar z).natDegree:ℤ)≤131071+M.overhead at h;omega
  have enough:S.card≤2*H.natDegree*seedWeight d u*seedWeight d s+
      2*ordWeight d r*(V*seedWeight d s+X₁*seedWeight d u):=by
    by_cases uz:u=0
    · subst u
      by_cases vz:V=0
      · have raw:=Checkpoint.MidJoinStockWords.ZeroSeeds.roots F (part.trans sub) H hn (fun i=>Nat.eq_zero_of_le_zero ((hc i).trans_eq vz)) (fun z hz=>surf z (part hz))
        have first:H.natDegree≤2*H.natDegree*seedWeight d 0*seedWeight d s:=
          ((Nat.le_mul_of_pos_left _ (by decide:0<2)).trans (Nat.le_mul_of_pos_right _ rb)).trans (Nat.le_mul_of_pos_right _ ref)
        exact raw.trans (first.trans (Nat.le_add_right ..))
      · have raw:=Checkpoint.MidJoinStockWords.WordRates.constant_regular F N gp nonlinear total (part.trans sub) phys dp gap tame
          (fun z hz=>laws z (part hz)) good
        apply raw.trans
        apply (Nat.le_mul_of_pos_left (ordWeight d r) (by decide:0<2)).trans
        apply (Nat.le_mul_of_pos_right _ (show 0<V*seedWeight d s+X₁*seedWeight d 0 from
          (Nat.mul_pos (Nat.pos_of_ne_zero vz) ref).trans_le (Nat.le_add_right ..))).trans
        exact Nat.le_add_left .. 
    obtain ⟨ay,byDeg⟩:=NativeGraphMarks.equation_degrees N gp
    have ax j i:((N.poly.coeff j).coeff i).degreeOf 0≤u:=(MvPolynomial.degreeOf_le_totalDegree ..).trans (total j i)
    by_cases sz:s=0
    · have restrict (j:ℕ):Checkpoint.MidJoinStockWords.OneSeed.supportedOn 0 (N.poly.coeff j):=by
        intro i k ne
        have kk:k=1:=by fin_cases k <;>simp_all
        rw [kk];exact Nat.eq_zero_of_le_zero ((one j i).trans_eq sz)
      have restrictB:Checkpoint.MidJoinStockWords.OneSeed.supportedOn 0 (rhs N):=by intro i k nk;simpa [rhs,coeff_neg] using restrict 0 i k nk
      have c:=Checkpoint.MidJoinStockWords.OneSeed.native F (part.trans sub) 0 rp (Nat.pos_of_ne_zero uz) dp gap fit tame
        (den N) (rhs N) H ay (byDeg.trans (by dsimp [r];omega)) (restrict 1) restrictB
        (ax 1) (fun i=>by simpa [rhs,coeff_neg] using ax 0 i) hn le_rfl
        (fun i=>(MvPolynomial.degreeOf_le_totalDegree ..).trans (hc i)) deg
        (fun z hz=>laws z (part hz)) good (fun z hz=>surf z (part hz))
      have notzero (no:¬Checkpoint.MidJoinStockWords.OneSeed.supportedOn 0 H):0<X₁:=by
        by_contra! zero
        apply no
        intro i k ne
        have kk:k=1:=by fin_cases k <;>simp_all
        rw [kk]
        exact Nat.eq_zero_of_le_zero (((KoalaRect.axisDegree_le_iff H 1 X₁).mp le_rfl i).trans zero)
      have nn:0≤MarkedAdaptive.price (Fintype.card I) d 179720:=by unfold MarkedAdaptive.price;positivity
      exact EarlyJoinBridgeRectNative.one_axis_price (Checkpoint.MidJoinStockWords.OneSeed.supportedOn 0 H) nn c notzero _ _ (ceil_sides d u r).1 (ceil_sides d u r).2 ref
    let U:Fin 2→ℕ:=![u,s]
    let W:Fin 2→ℕ:=![V,X₁]
    have axis j i (k:Fin 2):((N.poly.coeff j).coeff i).degreeOf k≤U k:=by fin_cases k;exact ax j i;exact one j i
    have haxis (k:Fin 2) i:(H.coeff i).degreeOf k≤W k:=by
      fin_cases k
      · exact (MvPolynomial.degreeOf_le_totalDegree ..).trans (hc i)
      · exact (KoalaRect.axisDegree_le_iff H 1 X₁).mp le_rfl i
    have counted:=EarlyJoinBridgeRectNative.regular F (part.trans sub) U W rp (by intro k;fin_cases k;exact Nat.pos_of_ne_zero uz;exact Nat.pos_of_ne_zero sz)
      dp gap tame (den N) (rhs N) H ay (byDeg.trans (by dsimp [r];omega)) (fun k i=>axis 1 i k)
      (fun k i=>by simpa only [rhs,coeff_neg,MvPolynomial.degreeOf_neg] using axis 0 i k) hn le_rfl haxis deg
      (fun z hz=>⟨laws z (part hz),good z hz,surf z (part hz)⟩)
    exact round_area counted
  dsimp only [r,V,X₁] at enough
  omega

end
end Research6969.EarlyJoinBridgeRectWordPrice
end Z6969Source2547

section Z6969Source2548
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePriceMethod
noncomputable section
open K1 (K I p)
open K1_14 (Jet Equation FX L atX jetAt graphEval)
open K1_14_1 (PoleData CRTLift poleProduct MarkResidues)
open K1_14_2_2_2_1 (seedDegree)
open K1_14_3 (Surface SeedField)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open Finset Polynomial
open scoped Classical Differential
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000

inductive Mode where | marked | markedAxis | affine | surface | separate | ambient | node (fee:ℕ)
deriving DecidableEq
structure Rate where
  cash:ℕ
  y:ℕ
  seed:ℕ
  axis:ℕ
deriving DecidableEq

def rates (m:Mode) (d a u sideCap g allSeed:ℕ):Rate:=
  let b:=EarlyJoinBridgeHeightRates.side d u
  let x:=EarlyJoinBridgeHeightRates.side d sideCap
  let y:=EarlyJoinBridgeHeightRates.ordinate d (a-1)
  let bad:=(2*a-1)*((p+1)*u)
  match m with
  | .marked=>⟨EarlyJoinBridgeThreeLedger.tail g,0,EarlyJoinBridgeThreeLedger.rate g*p,0⟩
  | .markedAxis=>⟨EarlyJoinBridgeThreeLedger.tail g+EarlyJoinBridgeThreeLedger.rate g*allSeed,0,0,EarlyJoinBridgeThreeLedger.rate g*p⟩
  | .affine=>⟨EarlyJoinBridgeWholeAffine.fee d (max 1 u),0,0,0⟩
  | .surface=>⟨bad,b^2,2*b*y,0⟩
  | .separate=>⟨bad,2*b*x,2*y*x,2*y*b⟩
  | .ambient=>⟨bad+3*y*b^2,0,0,0⟩
  | .node fee=>⟨fee,0,0,0⟩

theorem rate_mono:Monotone EarlyJoinBridgeThreeLedger.rate:=by
  intro i j le
  by_cases zero:i=0
  · simp [zero,EarlyJoinBridgeThreeLedger.rate]
  · have jn:j≠0:=by omega
    simp only [EarlyJoinBridgeThreeLedger.rate,ite_eq_right zero,ite_eq_right jn]
    exact Nat.sub_le_sub_right (Nat.add_le_add (Near6969FactorPrice.rate_mono (max_le_max_left 3 le))
      (Nat.mul_le_mul_left 2 le)) _
theorem tail_mono:Monotone EarlyJoinBridgeThreeLedger.tail:=by
  intro i j le
  exact Nat.mul_le_mul (Nat.sub_le_sub_right (max_le_max_left 3 le) _) le

def Rate.pay (t:Rate) (f:Equation):ℕ:=
  t.cash+t.y*f.natDegree+t.seed*K1_14_4.seedDegree f+t.axis*KoalaRect.axisDegree f 1

/-- The native root tariff and both of its possible seed-width bounds. -/
theorem marked {u del} {M:P1.ModelAt 33775 u del} {Γ T:Finset K} (F:P1.FamilyAt 179720 M Γ)
    (sub:T⊆Γ) (hi:M.overhead.toNat≤2432) {f:Equation} (prim:f.IsPrimitive)
    (sep:(f.map (algebraMap K1_14.Seeds SeedField)).Separable) {k cap:ℕ} (small:k<64) (grade:f.natDegree≤k)
    (mass:K1_14_4.seedDegree f≤cap) (safe:(2*k-1)*cap<p) (roots:∀z∈T,(f.map (graphEval (M.label z))).eval (atX (F.scalar z))=0)
    (d a v side:ℕ):
    T.card≤(rates .marked d a v side k cap).pay f ∧ T.card≤(rates .markedAxis d a v side k cap).pay f := by
  have h:=EarlyJoinBridgeThreeLedger.marked F sub hi prim sep (grade.trans_lt small)
    ((Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 grade) _) mass).trans_lt safe) roots
  have coef:=rate_mono grade
  have tail:=tail_mono grade
  have density:=Nat.mul_le_mul_right p coef
  constructor
  · have cost:=h.1.trans (Nat.add_le_add (Nat.mul_le_mul_right _ density) tail)
    simpa [rates,Rate.pay,Nat.add_comm, Nat.add_left_comm,Nat.add_assoc] using cost
  · have cost:=h.2.trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul coef mass) (Nat.mul_le_mul_right _ density)) tail)
    simpa [rates,Rate.pay,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using cost

theorem nonlinear {u del} {M:P1.ModelAt 33775 u del} {Γ T:Finset K} (F:P1.FamilyAt 179720 M Γ) (sub:T⊆Γ)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (large:2≤G.graphDegree) {d v s:ℕ} (char:(2*G.graphDegree-1)*v<p)
    (top:∀j i,((N.poly.coeff j).coeff i).totalDegree≤v) (narrow:∀j i,((N.poly.coeff j).coeff i).degreeOf 1≤s)
    (ph:131071+M.overhead≤(d:ℤ)) (dp:0<d) (gap:d<179720) (tame:d<p) {f:Equation} (fn:f≠0)
    (laws:∀z∈T,Checkpoint.MidJoinStockWords.WordRates.law F N z) (roots:∀ z∈T,Checkpoint.MidJoinStockWords.WordRates.ev F z f=0) (k cap:ℕ):
    T.card≤(rates .surface d G.graphDegree v s k cap).pay f ∧
    T.card≤(rates .separate d G.graphDegree v s k cap).pay f ∧
    T.card≤(rates .ambient d G.graphDegree v s k cap).pay f:=by
  have ord:=Checkpoint.MidJoinStockWords.WordRates.on_surface F N gp large top char sub ph dp gap tame fn laws roots
  have rect:=EarlyJoinBridgeRectWordPrice.price F sub N gp large char top narrow ph dp gap tame fn laws roots
  have direct:=Checkpoint.MidJoinStockWords.WordRates.ambient F N gp large top char sub ph dp gap tame laws
  rw [EarlyJoinBridgeHeightRates.side_eq,EarlyJoinBridgeHeightRates.ordinate_eq d _ gap] at ord direct
  simp only [EarlyJoinBridgeHeightRates.side_eq,EarlyJoinBridgeHeightRates.ordinate_eq d _ gap] at rect
  constructor
  · exact ord.trans_eq (by simp [rates,Rate.pay];ring)
  constructor
  · exact rect.trans_eq (by simp [rates,Rate.pay];ring)
  · simpa [rates,Rate.pay] using direct

end
end Research6969.EarlyJoinBridgePriceMethod
end Z6969Source2548

section Z6969Source2549
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeDistinctCore
noncomputable section
open K1 (K p)
open K1_14 (Equation Jet)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField Surface)
open K1_14_2_2 (mass)
open Lower6960.Mid6971RescueGeometry (Model Family)
open Research6966
open PadeNativeQuotient (Native)
open EarlyJoinBridgeNormalPacket (Pair)
open EarlyJoinBridgePairedMarks (mainLabels rescueLabels)
open JointLedger (Book)
open Finset Polynomial
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {u del} {M:Model u del} {Γ} {F:Family M Γ} {D:PoleData M.overhead.toNat} {Crt:CRTLift D} {H:Jet}
variable {m r:Book} (P:Pair F Crt H m r) {G:Pade.Row SeedField} (B:Native G)
variable {f onEq offEq:Equation} (C:EarlyJoinBridgePairedComparison.Base P B f onEq offEq)

theorem shared_invoice (extra:ℕ) {off low hi seedMax axisMax:ℕ} (high:M.overhead.toNat≤2432) (three:3≤P.mainGrade)
    (small:off<64) (safe:(2*off-1)*m.seedMass<p) (offCap:C.main.offEq.natDegree≤off)
    (lowG:low≤C.main.onEq.natDegree) (highG:C.main.onEq.natDegree≤hi)
    (maxSeed:K1_14_4.seedDegree C.main.onEq≤seedMax) (maxAxis:KoalaRect.axisDegree C.main.onEq 1≤axisMax)
    (K₀ coefficientY coefficientSeed coefficientAxis:ℤ) (positive:0≤coefficientAxis)
    (localFee:(C.main.onLabels.card:ℤ)+extra≤K₀+coefficientY*C.main.onEq.natDegree+
      coefficientSeed*K1_14_4.seedDegree C.main.onEq+coefficientAxis*KoalaRect.axisDegree C.main.onEq 1)
    (rcost:ℕ)
    (rescue:(rescueLabels P).card≤extra+r.ordinateCredit*C.rescueFull.natDegree+
      r.seedCredit*K1_14_4.seedDegree C.rescueFull+rcost):
    (Γ.card:ℤ)≤m.fee+r.fee+EarlyJoinBridgeGraphLedger.excess m P.mainGrade off low hi seedMax axisMax
        K₀ coefficientY coefficientSeed coefficientAxis+rcost := by
  obtain ⟨t,td,te,tv,tw,ta,n₀,n₁⟩:=EarlyJoinBridgeGraphLedger.inputs C.main (EarlyJoinBridgePairedMarks.main_sub P) high m P.mainGrade off
    three P.aSrc P.mainActive P.mainOrigin P.mainDegreeCap P.boundsM offCap small safe 1
  let q:= { t with onMarks:=t.onMarks+extra }
  have step:=EarlyJoinBridgeGraphLedger.bound q low hi seedMax axisMax K₀ coefficientY coefficientSeed coefficientAxis
    (by simpa only [q,td,tv,ta,n₀,Nat.cast_add] using localFee) (td ▸ lowG) (td ▸ highG) (tv ▸ maxSeed) (ta ▸ maxAxis) positive
  dsimp only [q] at step
  rw [td,te,tv,tw,n₀,n₁,Nat.cast_add] at step
  have funding:=EarlyJoinBridgePairedComparison.budgets P B C
  have funds:(P.paid.card:ℤ)+m.ordinateCredit*((C.main.onEq.natDegree:ℤ)+C.main.offEq.natDegree)+
      m.seedCredit*((K1_14_4.seedDegree C.main.onEq:ℤ)+K1_14_4.seedDegree C.main.offEq)+
      r.ordinateCredit*(C.rescueFull.natDegree:ℤ)+r.seedCredit*(K1_14_4.seedDegree C.rescueFull:ℤ)≤m.fee+r.fee:=by
    exact_mod_cast funding
  have part:=C.main.size
  have total:(Γ.card:ℤ)≤P.paid.card+((C.main.onLabels.card:ℤ)+C.main.offLabels.card)+(rescueLabels P).card:=by
    exact_mod_cast (part ▸ EarlyJoinBridgePairedMarks.total P)
  have rp:((rescueLabels P).card:ℤ)≤extra+r.ordinateCredit*(C.rescueFull.natDegree:ℤ)+
      r.seedCredit*(K1_14_4.seedDegree C.rescueFull:ℤ)+rcost:=by exact_mod_cast rescue
  linarith only [step,funds,total,rp]

theorem invoice {off low hi seedMax axisMax:ℕ} (high:M.overhead.toNat≤2432) (three:3≤P.mainGrade)
    (small:off<64) (safe:(2*off-1)*m.seedMass<p) (offCap:C.main.offEq.natDegree≤off)
    (lowG:low≤C.main.onEq.natDegree) (highG:C.main.onEq.natDegree≤hi)
    (maxSeed:K1_14_4.seedDegree C.main.onEq≤seedMax) (maxAxis:KoalaRect.axisDegree C.main.onEq 1≤axisMax)
    (K₀ coefficientY coefficientSeed coefficientAxis:ℤ) (positive:0≤coefficientAxis)
    (localFee:(C.main.onLabels.card:ℤ)≤K₀+coefficientY*C.main.onEq.natDegree+
      coefficientSeed*K1_14_4.seedDegree C.main.onEq+coefficientAxis*KoalaRect.axisDegree C.main.onEq 1)
    (rcost:ℕ)
    (rescue:(rescueLabels P).card≤r.ordinateCredit*C.rescueFull.natDegree+
      r.seedCredit*K1_14_4.seedDegree C.rescueFull+rcost):
    (Γ.card:ℤ)≤m.fee+r.fee+EarlyJoinBridgeGraphLedger.excess m P.mainGrade off low hi seedMax axisMax
        K₀ coefficientY coefficientSeed coefficientAxis+rcost := by
  apply shared_invoice P B C 0 high three small safe offCap lowG highG maxSeed maxAxis
    K₀ coefficientY coefficientSeed coefficientAxis positive _ rcost _
  · simpa using localFee
  · simpa using rescue


end
end Research6969.EarlyJoinBridgeDistinctCore
end Z6969Source2549

section Z6969Source2550
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairCell
noncomputable section
open Finset Polynomial
open K1 (K I p)
open K1_14 (Jet Equation FX L)
open K1_14_2_2_2_1 (seedDegree)
open K1_14_3 (Surface SeedField ProjectedProduct)
open Lower6960.Mid6971RescueGeometry (word)
open Research6966
open EarlyJoinBridgeNormalPacket.NormalCatalogue (mainBook rescueBook savedMainGrade savedRescueGrade seed)
open EarlyJoinBridgeHighPackets (State)
open EarlyJoinBridgeNormalGeometry (Geometry helper nativeHelper)
open EarlyJoinBridgePriceMethod (Mode Rate)
open scoped Classical
set_option maxRecDepth 14000
set_option maxHeartbeats 1900000

structure Row where
  lowerGrade:ℕ
  upperGrade:ℕ
  content:ℕ
  graph:ℕ
  seedLo:ℕ
  seedHi:Option ℕ
  axisLo:ℕ
  axisHi:Option ℕ
  wt:ℕ
  tests:List EarlyJoinBridgeMeasuredBound.Test
  rect:List EarlyJoinBridgeAxisTests.Test

def Row.off (b:Row):=b.content-b.graph
def Row.cross (b:Row):=2+b.graph-1
def Row.loPrimary (b:Row):=b.lowerGrade-b.off-b.cross
def Row.cap (b:Row) (i:Fin 18):EarlyJoinBridgeNormalGeometry.Bounds:=
  EarlyJoinBridgeNormalGeometry.limits ⟨b.upperGrade,(mainBook i).seedMass+(rescueBook i).seedMass⟩ b.tests (if b.axisHi.isSome then b.rect else [])
    b.graph b.seedLo b.wt b.seedHi b.axisLo (b.axisHi.getD 0)
def Row.gm (b:Row) (i:Fin 18):=min (b.cap i).grade (savedMainGrade i)
def Row.vm (b:Row) (i:Fin 18):=min (b.cap i).seed (mainBook i).seedMass
def Row.gr (b:Row) (i:Fin 18):=min (b.cap i).grade (savedRescueGrade i)
def Row.vr (b:Row) (i:Fin 18):=min (b.cap i).seed (rescueBook i).seedMass

structure Facts {i} (s:State i) (b:Row):Prop where
  gradeLow:b.lowerGrade≤s.f.natDegree
  gradeHigh:s.f.natDegree≤b.upperGrade
  control:EarlyJoinBridgeNormalGeometry.content s=b.content
  degree:s.graph.graphDegree=b.graph
  seedLow:b.seedLo≤seedDegree s.native.poly
  seedHigh:∀v,b.seedHi=some v→seedDegree s.native.poly≤v
  axisLow:b.axisLo≤PadeNativeQuotient.axis s.native.poly 1
  axisHigh:∀v,b.axisHi=some v→PadeNativeQuotient.axis s.native.poly 1≤v
  physical:b.wt≤EarlyJoinBridgeNormalGeometry.weight s

theorem caps {i} (s:State i) (b:Row) (h:Facts s b) (z:Geometry s):
    z.onPoly.natDegree≤(b.cap i).grade ∧ K1_14_4.seedDegree z.onPoly≤(b.cap i).seed ∧
      KoalaRect.axisDegree z.onPoly 1≤(b.cap i).axis:=by
  cases height:b.axisHi with
  | none=>
    have bounds:=EarlyJoinBridgeNormalGeometry.measured s z b.tests [] b.upperGrade b.graph b.seedLo b.wt b.axisLo
      (PadeNativeQuotient.axis s.native.poly 1) b.seedHi h.gradeHigh h.degree h.seedLow h.seedHigh h.axisLow le_rfl h.physical
    simpa only [Row.cap,height,Option.isSome_none,Bool.false_eq_true,ite_false,Option.getD_none,
      EarlyJoinBridgeNormalGeometry.limits,EarlyJoinBridgeAxisTests.run] using bounds
  | some v=>
    have bounds:=EarlyJoinBridgeNormalGeometry.measured s z b.tests b.rect b.upperGrade b.graph b.seedLo b.wt b.axisLo v
      b.seedHi h.gradeHigh h.degree h.seedLow h.seedHigh h.axisLow (h.axisHigh v height) h.physical
    simpa only [Row.cap,height,Option.isSome_some,ite_true,Option.getD_some] using bounds

theorem primary_bounds {i} (s:State i) (b:Row) (h:Facts s b) (z:Geometry s):
    z.pairData.main.onEq.natDegree≤b.gm i ∧ K1_14_4.seedDegree z.pairData.main.onEq≤b.vm i ∧
      KoalaRect.axisDegree z.pairData.main.onEq 1≤(b.cap i).axis ∧ z.pairData.main.offEq.natDegree≤b.off := by
  obtain ⟨grade,seedCap,axis⟩:=caps s b h z
  have d:=natDegree_le_of_dvd z.pairData.mainOn_dvd z.onWitness.1.primitive.ne_zero
  have v:=JointOwnership.rescue_caps z.onWitness.1 z.pairData.mainOn_dvd
  have m:=EarlyJoinBridgeGraphPartition.measured z.pairData.main s.pair.aSrc s.pair.mainActive s.pair.mainOrigin
  have off:=natDegree_le_of_dvd z.pairData.mainOff_dvd z.offProduct.primitive.ne_zero
  refine ⟨le_min (d.trans grade) (((Nat.le_add_right ..).trans (m.1.trans s.pair.mainDegreeCap)).trans_eq s.mainGrade),
    le_min (v.2.1.trans seedCap) ((Nat.le_add_right ..).trans (m.2.trans s.pair.boundsM)),(v.2.2 1).trans axis,?_⟩
  have bound:=z.offCap
  rw [h.control,h.degree] at bound
  exact off.trans bound

theorem distinct_total {i} (s:State i) (b:Row) (h:Facts s b) (z:Geometry s)
    (different:GraphIntersection.determinant (nativeHelper s) s.native≠0):
    z.pairData.rescueFull.natDegree≤b.off+b.cross ∧ s.f.natDegree≤z.pairData.main.onEq.natDegree+b.off+b.cross := by
  have d0:=EarlyJoinBridgeNormalGeometry.helper_degree s
  have pos:0<s.graph.graphDegree:=by unfold Pade.Row.graphDegree;exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  have d1:=(EarlyJoinBridgeSharedGraphCount.degrees (nativeHelper s) s.native (PhysicalHelperTariff.primitive s.prime s.slope) s.gp
    (by omega) pos (EarlyJoinBridgeNormalGeometry.helper_cap s) ((K1_14_2_2_2_1.seedDegree_le s.native.poly _).mp le_rfl)).1
  rw [d0,h.degree] at d1
  have off:=z.offCap
  rw [h.control,h.degree] at off
  obtain ⟨r,total⟩:=EarlyJoinBridgePairedComparison.distinct s.pair (nativeHelper s) s.native z.pairData s.product z.offProduct
    (PhysicalHelperTariff.primitive s.prime s.slope) s.gp rfl different d1 off
  exact ⟨r,total⟩

theorem distinct_bounds {i} (s:State i) (b:Row) (h:Facts s b) (z:Geometry s)
    (different:GraphIntersection.determinant (nativeHelper s) s.native≠0):
    z.pairData.rescueFull.natDegree≤b.off+b.cross ∧ b.loPrimary≤z.pairData.main.onEq.natDegree := by
  obtain ⟨rcap,all⟩:=distinct_total s b h z different
  have left:=h.gradeLow
  exact ⟨rcap,by unfold Row.loPrimary;omega⟩

end
end Research6969.EarlyJoinBridgePairCell
end Z6969Source2550

section Z6969Source2551
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeOnTariff
noncomputable section
open K1 (K I p)
open K1_14 (Jet Equation FX L Seeds jetAt atX graphEval)
open K1_14_1 (PoleData CRTLift MarkResidues poleProduct)
open K1_14_3 (Surface SeedField)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open EarlyJoinBridgePriceMethod (Mode Rate)
open Finset Polynomial
open scoped Classical Differential
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000

def Legal (how:Mode) (a:ℕ) (height narrow:Option ℕ) (grade mainSeed last cutoff:ℕ):Prop:=
  match how with
  | .marked=>grade<64 ∧ (2*grade-1)*mainSeed<p
  | .markedAxis=>grade<64 ∧ (2*grade-1)*mainSeed<p
  | .affine=>a=1 ∧ height.isSome=true ∧ max 1 (height.getD 0)<p
  | .surface=>2≤a ∧ height.isSome=true ∧ (2*a-1)*(height.getD 0)<p
  | .ambient=>2≤a ∧ height.isSome=true ∧ (2*a-1)*(height.getD 0)<p
  | .separate=>2≤a ∧ height.isSome=true ∧ narrow.isSome=true ∧ (2*a-1)*(height.getD 0)<p
  | .node fee=>a=2 ∧ height.isSome=true ∧ 3*height.getD 0<p ∧ Checkpoint.EarlyJoinNode.Valid last (height.getD 0) cutoff fee

instance (how a h s g v last w):Decidable (Legal how a h s g v last w):=by
  cases how <;>unfold Legal <;>infer_instance

def NodeGuard (how:Mode) (act cutoff:ℕ):Prop:=match how with | .node _=>act<cutoff | _=>True

theorem selected {u:Option ℕ} (yes:u.isSome=true):u=some (u.getD 0):=by
  cases u <;> simp_all

theorem degree_bound {h:ℤ} (bound:h.toNat≤2432):131071+h≤(133503:ℤ):=by omega

end
end Research6969.EarlyJoinBridgeOnTariff
end Z6969Source2551

section Z6969Source2552
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairPrices
open K1 (p)
open EarlyJoinBridgeHighPackets (State)
open EarlyJoinBridgeNormalPacket.NormalCatalogue (mainBook rescueBook savedMainGrade savedRescueGrade seed)
open EarlyJoinBridgePairCell (Row)
open EarlyJoinBridgePriceMethod (Mode Rate)
open Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 12500

inductive Rescue where | whole | intersection
deriving DecidableEq
inductive Same where | impossible | marked | surface | node (allowance:ℕ)
deriving DecidableEq

structure Decision where
  main:Mode
  rescue:Rescue
  same:Same
  cutoff:ℕ

abbrev d:ℕ:=133503
def sx (i:Fin 18):=EarlyJoinBridgeHeightRates.side d (seed i)
def sy:=EarlyJoinBridgeHeightRates.ordinate d 1
def modeNode:Mode→Bool | .node _=>true | _=>false
def primaryRate (b:Row) (i:Fin 18) (p:Decision):Rate:=
  EarlyJoinBridgePriceMethod.rates p.main d b.graph (b.seedHi.getD 0) (b.axisHi.getD 0) (b.gm i) (mainBook i).seedMass

def primaryCharge (b:Row) (i:Fin 18) (p:Decision):ℤ:=
  let t:=primaryRate b i p
  EarlyJoinBridgeGraphLedger.excess (mainBook i) (savedMainGrade i) b.off b.loPrimary (b.gm i) (b.vm i) (b.cap i).axis
    ((savedMainGrade i)^2+t.cash:ℕ) t.y t.seed t.axis

def crossCharge (b:Row) (i:Fin 18):ℕ:=b.cross*(sx i)^2+2*(seed i+b.seedHi.getD 0)*sx i*sy

def rescueCharge (b:Row) (i:Fin 18) (p:Decision):ℕ:=
  match p.rescue with
  | .whole=>EarlyJoinBridgeRescuePrice.ticket (rescueBook i) (b.off+b.cross) (sx i) sy
  | .intersection=>EarlyJoinBridgeRescuePrice.ticket (rescueBook i) b.off (sx i) sy+
      if modeNode p.main then 0 else crossCharge b i

def distinctOK (b:Row) (i:Fin 18) (p:Decision):Prop:=
  savedMainGrade i<b.loPrimary ∨
  (EarlyJoinBridgeOnTariff.Legal p.main b.graph b.seedHi b.axisHi (b.gm i) (mainBook i).seedMass 2432 p.cutoff ∧
    (match p.rescue with | .whole=>True | .intersection=>modeNode p.main=true ∨ b.seedHi.isSome=true) ∧
    ((mainBook i).fee:ℤ)+(rescueBook i).fee+primaryCharge b i p+rescueCharge b i p≤EarlyJoinBridgeCertifiedCell.target)

def impossible (b:Row) (i:Fin 18):Prop:=
  b.graph≠2 ∨ seed i<b.seedLo ∨ (match b.seedHi with | none=>False | some v=>v<seed i) ∨
    savedRescueGrade i<b.lowerGrade-b.off

def sameOK (b:Row) (i:Fin 18) (p:Decision):Prop:=
  let pay:=EarlyJoinBridgeSameCore.due (mainBook i) (rescueBook i) b.off b.lowerGrade (b.gr i) (b.vr i)
  match p.same with
  | .impossible=>impossible b i
  | .marked=>(b.gr i)<64 ∧ (2*b.gr i-1)*b.vr i<K1.p ∧
      pay (EarlyJoinBridgeThreeLedger.tail (b.gr i)) 0 (JointLedger.coefficient (b.gr i))≤EarlyJoinBridgeCertifiedCell.target
  | .surface=>pay 0 ((sx i)^2:ℕ) (2*sx i*sy:ℕ)≤EarlyJoinBridgeCertifiedCell.target
  | .node fee=>b.graph=2 ∧ b.seedHi.isSome=true ∧ 3*b.seedHi.getD 0<K1.p ∧ Checkpoint.EarlyJoinNode.Valid 2432 (b.seedHi.getD 0) p.cutoff fee ∧
      pay fee 0 0≤EarlyJoinBridgeCertifiedCell.target

def valid (b:Row) (i:Fin 18) (p:Decision):Prop:=
  b.content<b.lowerGrade ∧ 3≤savedMainGrade i ∧ b.off+b.cross<64 ∧ (2*b.off-1)*(mainBook i).seedMass<K1.p ∧
  (2*(b.off+b.cross)-1)*(rescueBook i).seedMass<K1.p ∧ distinctOK b i p ∧ sameOK b i p

instance (b:Row) (i:Fin 18):Decidable (impossible b i):=by unfold impossible;cases b.seedHi <;>infer_instance
instance (b:Row) (i:Fin 18) (p:Decision):Decidable (distinctOK b i p):=by unfold distinctOK;cases p.rescue <;>infer_instance
instance (b:Row) (i:Fin 18) (p:Decision):Decidable (sameOK b i p):=by unfold sameOK;cases p.same <;>infer_instance
instance (b:Row) (i:Fin 18) (p:Decision):Decidable (valid b i p):=by unfold valid;infer_instance
end Research6969.EarlyJoinBridgePairPrices
end Z6969Source2552

section Z6969Source2553
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairRoute
noncomputable section
open EarlyJoinBridgeHighPackets (State)
open EarlyJoinBridgeOrdinaryRoute (Region)
open EarlyJoinBridgePairCell (Row)
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000

structure Window where
  region:Region
  axisLo:ℕ
  axisHi:Option ℕ
  weightLo:ℕ
  weightHi:Option ℕ
deriving DecidableEq

def of_row (b:Row) (wh:Option ℕ):Window:=
  ⟨⟨b.lowerGrade,b.upperGrade,b.content,b.graph,b.seedLo,b.seedHi⟩,b.axisLo,b.axisHi,b.wt,wh⟩

structure Applies {i} (s:State i) (w:Window):Prop where
  root:EarlyJoinBridgeNormalRoute.Applies s w.region
  al:w.axisLo≤Research6966.PadeNativeQuotient.axis s.native.poly 1
  ah:∀n,w.axisHi=some n→Research6966.PadeNativeQuotient.axis s.native.poly 1≤n
  wl:w.weightLo≤EarlyJoinBridgeNormalGeometry.weight s
  wh:∀n,w.weightHi=some n→EarlyJoinBridgeNormalGeometry.weight s<n

abbrev Done (i:Fin 18) (w:Window):Prop:=∀s:State i,Applies s w→s.labels.card≤EarlyJoinBridgeCertifiedCell.target

theorem facts {i} {s:State i} {b:Row} {w:Option ℕ} (h:Applies s (of_row b w)):EarlyJoinBridgePairCell.Facts s b :=
  ⟨h.root.1,h.root.2.1,h.root.2.2.1,h.root.2.2.2.1,h.root.2.2.2.2.1,h.root.2.2.2.2.2,h.al,h.ah,h.wl⟩

theorem weight {i r l u low high} (cut:ℕ)
    (left:Done i ⟨r,l,u,low,some cut⟩) (right:Done i ⟨r,l,u,cut,high⟩):
    Done i ⟨r,l,u,low,high⟩:=by
  intro s h
  by_cases below:EarlyJoinBridgeNormalGeometry.weight s<cut
  · exact left s ⟨h.root,h.al,h.ah,h.wl,fun v eq=>by
      have same:cut=v:=Option.some.inj eq;simpa [←same] using below⟩
  · exact right s ⟨h.root,h.al,h.ah,Nat.le_of_not_lt below,h.wh⟩

theorem axis {i r lo hi w high} (cut:ℕ)
    (left:Done i ⟨r,lo,some cut,w,high⟩) (right:Done i ⟨r,cut+1,hi,w,high⟩):
    Done i ⟨r,lo,hi,w,high⟩:=by
  intro s h
  by_cases below:Research6966.PadeNativeQuotient.axis s.native.poly 1≤cut
  · exact left s ⟨h.root,h.al,fun v eq=>by
      have same:cut=v:=Option.some.inj eq;simpa [←same] using below,h.wl,h.wh⟩
  · exact right s ⟨h.root,by change cut+1≤_;omega,h.ah,h.wl,h.wh⟩

theorem axes_of_total {i e top c a lo hi wt high}
    (all:Done i ⟨⟨e,top,c,a,lo,some hi⟩,0,some hi,wt,high⟩):
    Done i ⟨⟨e,top,c,a,lo,some hi⟩,0,none,wt,high⟩:=by
  intro s h
  have seed:=h.root.2.2.2.2.2 hi rfl
  have axis:Research6966.PadeNativeQuotient.axis s.native.poly 1≤hi:=
    (Checkpoint.EarlyJoinBridgeRectOps.axis_seed s.native.poly 1).trans seed
  exact all s ⟨h.root,h.al,fun v eq=>by have same:hi=v:=Option.some.inj eq;simpa [←same] using axis,h.wl,h.wh⟩

theorem grade {i e top c a sl su l u w wh} (mid:ℕ)
    (left:Done i ⟨⟨e,mid,c,a,sl,su⟩,l,u,w,wh⟩)
    (right:Done i ⟨⟨mid+1,top,c,a,sl,su⟩,l,u,w,wh⟩) :
    Done i ⟨⟨e,top,c,a,sl,su⟩,l,u,w,wh⟩:=by
  intro s h
  obtain ⟨gl,gh,ct,d,low,up⟩:=h.root
  by_cases lower:s.f.natDegree≤mid
  · exact left s ⟨⟨gl,lower,ct,d,low,up⟩,h.al,h.ah,h.wl,h.wh⟩
  · exact right s ⟨⟨by change mid+1≤_;omega,gh,ct,d,low,up⟩,h.al,h.ah,h.wl,h.wh⟩

theorem splitSeed {i e top c a lo hi l u w wh} (cut:ℕ)
    (left:Done i ⟨⟨e,top,c,a,lo,some cut⟩,l,u,w,wh⟩)
    (right:Done i ⟨⟨e,top,c,a,cut+1,some hi⟩,l,u,w,wh⟩) :
    Done i ⟨⟨e,top,c,a,lo,some hi⟩,l,u,w,wh⟩:=by
  intro s h
  obtain ⟨gl,gh,ct,d,low,up⟩:=h.root
  by_cases lower:K1_14_2_2_2_1.seedDegree s.native.poly≤cut
  · exact left s ⟨⟨gl,gh,ct,d,low,fun v eq=>by
      have same:cut=v:=Option.some.inj eq
      simpa [←same] using lower⟩,h.al,h.ah,h.wl,h.wh⟩
  · exact right s ⟨⟨gl,gh,ct,d,by change cut+1≤_;omega,up⟩,h.al,h.ah,h.wl,h.wh⟩

theorem start {i} (r:Region) (all:Done i ⟨r,0,none,r.graph*(131071-2432)-1,none⟩):EarlyJoinBridgeNormalRoute.Done i r:=by
  intro s h
  have degree:=h.2.2.2.1
  exact all s ⟨h,Nat.zero_le _,by simp,degree ▸ EarlyJoinBridgeNormalGeometry.base s,by simp⟩

end
end Research6969.EarlyJoinBridgePairRoute
end Z6969Source2553


end Merged_CP_EarlyJoinBridgePairRules

-- merge9 module CP_EarlyJoinBridgePairInvoices
section Merged_CP_EarlyJoinBridgePairInvoices

set_option Elab.async false

section Z6969Source2554
set_option autoImplicit true
set_option Elab.async false
namespace Research6969.EarlyJoinBridgeOnTariff
noncomputable section
open K1 (K I p)
open K1_14 (Jet Equation FX L Seeds jetAt atX graphEval)
open K1_14_1 (PoleData CRTLift MarkResidues poleProduct)
open K1_14_3 (Surface SeedField)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open EarlyJoinBridgePriceMethod (Mode Rate)
open Finset Polynomial
open scoped Classical Differential
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000

theorem marked_marks {u del} {M:P1.ModelAt 33775 u del} {Γ T:Finset K} (F:P1.FamilyAt 179720 M Γ)
    (sub:T⊆Γ) {D:PoleData M.overhead.toNat} (Crt:CRTLift D) {G:Pade.Row SeedField} (N:Native G)
    (gp:G.primitive) (phys:HelperPhysicalModel.Model Crt N.poly)
    {parents:Finset Surface} (owners:NativeAffineRows.Owned F T parents N)
    {f:Equation} (prim:f.IsPrimitive) (sep:(f.map (algebraMap Seeds SeedField)).Separable)
    (roots:∀z∈T,(f.map (graphEval (M.label z))).eval (atX (F.scalar z))=0)
    (grade v cap:ℕ) (width axis:Option ℕ)  (legal:Legal .marked G.graphDegree width axis grade v 2432 cap)
    (limit:f.natDegree≤grade) (seed:K1_14_4.seedDegree f≤v)
    (trueWidth:∀u,width=some u→K1_14_2_2_2_1.seedDegree N.poly≤u)
    (trueAxis:∀u,axis=some u→PadeNativeQuotient.axis N.poly 1≤u)
    (lo:2412≤M.overhead.toNat) (hi:M.overhead.toNat≤2432)
    (nodeGuard:NodeGuard .marked (RawPhysicalDegree.weight (131071-M.overhead.toNat) (131071-M.overhead.toNat-1) phys.raw) cap)
    (nodes:∀i:I,(poleProduct D).eval (algebraMap K L (K1.node i))≠0)
    (res:∀z∈T,MarkResidues D (M.label z) (F.scalar z)):
    T.card≤(EarlyJoinBridgePriceMethod.rates .marked 133503 G.graphDegree (width.getD 0) (axis.getD 0) grade v).pay f:=by
  exact (EarlyJoinBridgePriceMethod.marked F sub (hi.trans (by decide)) prim sep legal.1 limit seed legal.2 roots
    133503 G.graphDegree (width.getD 0) (axis.getD 0)).1

end
end Research6969.EarlyJoinBridgeOnTariff
end Z6969Source2554

section Z6969Source2555
set_option autoImplicit true
set_option Elab.async false
namespace Research6969.EarlyJoinBridgeOnTariff
noncomputable section
open K1 (K I p)
open K1_14 (Jet Equation FX L Seeds jetAt atX graphEval)
open K1_14_1 (PoleData CRTLift MarkResidues poleProduct)
open K1_14_3 (Surface SeedField)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open EarlyJoinBridgePriceMethod (Mode Rate)
open Finset Polynomial
open scoped Classical Differential
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000

theorem markedAxis_marks {u del} {M:P1.ModelAt 33775 u del} {Γ T:Finset K} (F:P1.FamilyAt 179720 M Γ)
    (sub:T⊆Γ) {D:PoleData M.overhead.toNat} (Crt:CRTLift D) {G:Pade.Row SeedField} (N:Native G)
    (gp:G.primitive) (phys:HelperPhysicalModel.Model Crt N.poly)
    {parents:Finset Surface} (owners:NativeAffineRows.Owned F T parents N)
    {f:Equation} (prim:f.IsPrimitive) (sep:(f.map (algebraMap Seeds SeedField)).Separable)
    (roots:∀z∈T,(f.map (graphEval (M.label z))).eval (atX (F.scalar z))=0)
    (grade v cap:ℕ) (width axis:Option ℕ)  (legal:Legal .markedAxis G.graphDegree width axis grade v 2432 cap)
    (limit:f.natDegree≤grade) (seed:K1_14_4.seedDegree f≤v)
    (trueWidth:∀u,width=some u→K1_14_2_2_2_1.seedDegree N.poly≤u)
    (trueAxis:∀u,axis=some u→PadeNativeQuotient.axis N.poly 1≤u)
    (lo:2412≤M.overhead.toNat) (hi:M.overhead.toNat≤2432)
    (nodeGuard:NodeGuard .markedAxis (RawPhysicalDegree.weight (131071-M.overhead.toNat) (131071-M.overhead.toNat-1) phys.raw) cap)
    (nodes:∀i:I,(poleProduct D).eval (algebraMap K L (K1.node i))≠0)
    (res:∀z∈T,MarkResidues D (M.label z) (F.scalar z)):
    T.card≤(EarlyJoinBridgePriceMethod.rates .markedAxis 133503 G.graphDegree (width.getD 0) (axis.getD 0) grade v).pay f:=by
  exact (EarlyJoinBridgePriceMethod.marked F sub (hi.trans (by decide)) prim sep legal.1 limit seed legal.2 roots
    133503 G.graphDegree (width.getD 0) (axis.getD 0)).2

end
end Research6969.EarlyJoinBridgeOnTariff
end Z6969Source2555

section Z6969Source2556
set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 100000
namespace Research6969.EarlyJoinBridgeOnTariff
noncomputable section
open K1 (K I p)
open K1_14 (Jet Equation FX L Seeds jetAt atX graphEval)
open K1_14_1 (PoleData CRTLift MarkResidues poleProduct)
open K1_14_3 (Surface SeedField)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open EarlyJoinBridgePriceMethod (Mode Rate)
open Finset Polynomial
open scoped Classical Differential
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000

attribute [local irreducible] EarlyJoinBridgeWholeAffine.fee EarlyJoinBridgeHeightRates.side EarlyJoinBridgeHeightRates.ordinate
private theorem affine_pay (d a w x g u:ℕ) (f:Equation):
    (EarlyJoinBridgePriceMethod.rates .affine d a w x g u).pay f=EarlyJoinBridgeWholeAffine.fee d (max 1 w):=by
  simp only [EarlyJoinBridgePriceMethod.rates,EarlyJoinBridgePriceMethod.Rate.pay,Nat.zero_mul,Nat.add_zero]

set_option maxHeartbeats 100000
theorem affine_marks {u del} {M:P1.ModelAt 33775 u del} {Γ T:Finset K} (F:P1.FamilyAt 179720 M Γ)
    (sub:T⊆Γ) {D:PoleData M.overhead.toNat} (Crt:CRTLift D) {G:Pade.Row SeedField} (N:Native G)
    (gp:G.primitive) (phys:HelperPhysicalModel.Model Crt N.poly)
    {parents:Finset Surface} (owners:NativeAffineRows.Owned F T parents N)
    {f:Equation} (prim:f.IsPrimitive) (sep:(f.map (algebraMap Seeds SeedField)).Separable)
    (roots:∀z∈T,(f.map (graphEval (M.label z))).eval (atX (F.scalar z))=0)
    (grade v cap:ℕ) (width axis:Option ℕ)  (legal:Legal .affine G.graphDegree width axis grade v 2432 cap)
    (limit:f.natDegree≤grade) (seed:K1_14_4.seedDegree f≤v)
    (trueWidth:∀u,width=some u→K1_14_2_2_2_1.seedDegree N.poly≤u)
    (trueAxis:∀u,axis=some u→PadeNativeQuotient.axis N.poly 1≤u)
    (lo:2412≤M.overhead.toNat) (hi:M.overhead.toNat≤2432)
    (nodeGuard:NodeGuard .affine (RawPhysicalDegree.weight (131071-M.overhead.toNat) (131071-M.overhead.toNat-1) phys.raw) cap)
    (nodes:∀i:I,(poleProduct D).eval (algebraMap K L (K1.node i))≠0)
    (res:∀z∈T,MarkResidues D (M.label z) (F.scalar z)):
    T.card≤(EarlyJoinBridgePriceMethod.rates .affine 133503 G.graphDegree (width.getD 0) (axis.getD 0) grade v).pay f:=by
  rw [affine_pay]
  obtain ⟨linear,present,small⟩:=legal
  have member:T⊆EarlyJoinBridgeUnionTariffs.group F N parents:=by
    intro z hz
    obtain ⟨q,hq,contains,vanishes⟩:=owners z hz
    exact Finset.mem_filter.mpr ⟨sub hz,q,Finset.mem_filter.mpr ⟨hq,contains⟩,vanishes⟩
  have widthCap:K1_14_2_2_2_1.seedDegree N.poly≤max 1 (width.getD 0):=
    (trueWidth _ (selected present)).trans (le_max_right ..)
  exact (Finset.card_le_card member).trans (EarlyJoinBridgeUnionTariffs.affine (d:=133503) (w:=max 1 (width.getD 0))
    F N parents gp linear (Nat.zero_lt_one.trans_le (le_max_left ..)) small widthCap (degree_bound hi)
    (by decide:0<133503) (by decide:133503<179720) (by decide:133503<K1.p))

end
end Research6969.EarlyJoinBridgeOnTariff
end Z6969Source2556

section Z6969Source2557
set_option autoImplicit true
set_option Elab.async false
namespace Research6969.EarlyJoinBridgeOnTariff
noncomputable section
open K1 (K I p)
open K1_14 (Jet Equation FX L Seeds jetAt atX graphEval)
open K1_14_1 (PoleData CRTLift MarkResidues poleProduct)
open K1_14_3 (Surface SeedField)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open EarlyJoinBridgePriceMethod (Mode Rate)
open Finset Polynomial
open scoped Classical Differential
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000

theorem surface_marks {u del} {M:P1.ModelAt 33775 u del} {Γ T:Finset K} (F:P1.FamilyAt 179720 M Γ)
    (sub:T⊆Γ) {D:PoleData M.overhead.toNat} (Crt:CRTLift D) {G:Pade.Row SeedField} (N:Native G)
    (gp:G.primitive) (phys:HelperPhysicalModel.Model Crt N.poly)
    {parents:Finset Surface} (owners:NativeAffineRows.Owned F T parents N)
    {f:Equation} (prim:f.IsPrimitive) (sep:(f.map (algebraMap Seeds SeedField)).Separable)
    (roots:∀z∈T,(f.map (graphEval (M.label z))).eval (atX (F.scalar z))=0)
    (grade v cap:ℕ) (width axis:Option ℕ)  (legal:Legal .surface G.graphDegree width axis grade v 2432 cap)
    (limit:f.natDegree≤grade) (seed:K1_14_4.seedDegree f≤v)
    (trueWidth:∀u,width=some u→K1_14_2_2_2_1.seedDegree N.poly≤u)
    (trueAxis:∀u,axis=some u→PadeNativeQuotient.axis N.poly 1≤u)
    (lo:2412≤M.overhead.toNat) (hi:M.overhead.toNat≤2432)
    (nodeGuard:NodeGuard .surface (RawPhysicalDegree.weight (131071-M.overhead.toNat) (131071-M.overhead.toNat-1) phys.raw) cap)
    (nodes:∀i:I,(poleProduct D).eval (algebraMap K L (K1.node i))≠0)
    (res:∀z∈T,MarkResidues D (M.label z) (F.scalar z)):
    T.card≤(EarlyJoinBridgePriceMethod.rates .surface 133503 G.graphDegree (width.getD 0) (axis.getD 0) grade v).pay f:=by
  classical
  let d:=133503
  have ph:131071+M.overhead≤(d:ℤ):=degree_bound hi
  have dp:0<d:=by decide
  have gap:d<179720:=by decide
  have tame:d<p:=by decide
  have age:0<M.overhead.toNat:=(by decide:0<2412).trans_le lo
  have bounds (yes:width.isSome=true):∀j k,((N.poly.coeff j).coeff k).totalDegree≤width.getD 0:=
    (K1_14_2_2_2_1.seedDegree_le N.poly (width.getD 0)).mp (trueWidth _ (selected yes))
  have laws z (hz:z∈T):Checkpoint.MidJoinStockWords.WordRates.law F N z:=by
    obtain ⟨q,_,owned,atQ⟩:=owners z hz;exact NativeGraphMarks.mark_law N gp owned atQ
  have on z (hz:z∈T):Checkpoint.MidJoinStockWords.WordRates.ev F z f=0:=by
    have root:=roots z hz
    rw [Polynomial.eval_map] at root
    exact root
  obtain ⟨big,yes,char⟩:=legal
  have pay:=Checkpoint.MidJoinStockWords.WordRates.on_surface F N gp big (bounds yes) char sub ph dp gap tame prim.ne_zero laws on
  rw [EarlyJoinBridgeHeightRates.side_eq,EarlyJoinBridgeHeightRates.ordinate_eq d _ gap] at pay
  exact pay.trans_eq (by simp [EarlyJoinBridgePriceMethod.rates,EarlyJoinBridgePriceMethod.Rate.pay,d];ring)

end
end Research6969.EarlyJoinBridgeOnTariff
end Z6969Source2557

section Z6969Source2558
set_option autoImplicit true
set_option Elab.async false
namespace Research6969.EarlyJoinBridgeOnTariff
noncomputable section
open K1 (K I p)
open K1_14 (Jet Equation FX L Seeds jetAt atX graphEval)
open K1_14_1 (PoleData CRTLift MarkResidues poleProduct)
open K1_14_3 (Surface SeedField)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open EarlyJoinBridgePriceMethod (Mode Rate)
open Finset Polynomial
open scoped Classical Differential
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000

theorem ambient_marks {u del} {M:P1.ModelAt 33775 u del} {Γ T:Finset K} (F:P1.FamilyAt 179720 M Γ)
    (sub:T⊆Γ) {D:PoleData M.overhead.toNat} (Crt:CRTLift D) {G:Pade.Row SeedField} (N:Native G)
    (gp:G.primitive) (phys:HelperPhysicalModel.Model Crt N.poly)
    {parents:Finset Surface} (owners:NativeAffineRows.Owned F T parents N)
    {f:Equation} (prim:f.IsPrimitive) (sep:(f.map (algebraMap Seeds SeedField)).Separable)
    (roots:∀z∈T,(f.map (graphEval (M.label z))).eval (atX (F.scalar z))=0)
    (grade v cap:ℕ) (width axis:Option ℕ)  (legal:Legal .ambient G.graphDegree width axis grade v 2432 cap)
    (limit:f.natDegree≤grade) (seed:K1_14_4.seedDegree f≤v)
    (trueWidth:∀u,width=some u→K1_14_2_2_2_1.seedDegree N.poly≤u)
    (trueAxis:∀u,axis=some u→PadeNativeQuotient.axis N.poly 1≤u)
    (lo:2412≤M.overhead.toNat) (hi:M.overhead.toNat≤2432)
    (nodeGuard:NodeGuard .ambient (RawPhysicalDegree.weight (131071-M.overhead.toNat) (131071-M.overhead.toNat-1) phys.raw) cap)
    (nodes:∀i:I,(poleProduct D).eval (algebraMap K L (K1.node i))≠0)
    (res:∀z∈T,MarkResidues D (M.label z) (F.scalar z)):
    T.card≤(EarlyJoinBridgePriceMethod.rates .ambient 133503 G.graphDegree (width.getD 0) (axis.getD 0) grade v).pay f:=by
  classical
  let d:=133503
  have ph:131071+M.overhead≤(d:ℤ):=degree_bound hi
  have dp:0<d:=by decide
  have gap:d<179720:=by decide
  have tame:d<p:=by decide
  have age:0<M.overhead.toNat:=(by decide:0<2412).trans_le lo
  have bounds (yes:width.isSome=true):∀j k,((N.poly.coeff j).coeff k).totalDegree≤width.getD 0:=
    (K1_14_2_2_2_1.seedDegree_le N.poly (width.getD 0)).mp (trueWidth _ (selected yes))
  have laws z (hz:z∈T):Checkpoint.MidJoinStockWords.WordRates.law F N z:=by
    obtain ⟨q,_,owned,atQ⟩:=owners z hz;exact NativeGraphMarks.mark_law N gp owned atQ
  obtain ⟨big,yes,char⟩:=legal
  have pay:=Checkpoint.MidJoinStockWords.WordRates.ambient F N gp big (bounds yes) char sub ph dp gap tame laws
  rw [EarlyJoinBridgeHeightRates.side_eq,EarlyJoinBridgeHeightRates.ordinate_eq d _ gap] at pay
  simpa [EarlyJoinBridgePriceMethod.rates,EarlyJoinBridgePriceMethod.Rate.pay,d] using pay

end
end Research6969.EarlyJoinBridgeOnTariff
end Z6969Source2558

section Z6969Source2559
set_option autoImplicit true
set_option Elab.async false
namespace Research6969.EarlyJoinBridgeOnTariff
noncomputable section
open K1 (K I p)
open K1_14 (Jet Equation FX L Seeds jetAt atX graphEval)
open K1_14_1 (PoleData CRTLift MarkResidues poleProduct)
open K1_14_3 (Surface SeedField)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open EarlyJoinBridgePriceMethod (Mode Rate)
open Finset Polynomial
open scoped Classical Differential
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000

theorem separate_marks {u del} {M:P1.ModelAt 33775 u del} {Γ T:Finset K} (F:P1.FamilyAt 179720 M Γ)
    (sub:T⊆Γ) {D:PoleData M.overhead.toNat} (Crt:CRTLift D) {G:Pade.Row SeedField} (N:Native G)
    (gp:G.primitive) (phys:HelperPhysicalModel.Model Crt N.poly)
    {parents:Finset Surface} (owners:NativeAffineRows.Owned F T parents N)
    {f:Equation} (prim:f.IsPrimitive) (sep:(f.map (algebraMap Seeds SeedField)).Separable)
    (roots:∀z∈T,(f.map (graphEval (M.label z))).eval (atX (F.scalar z))=0)
    (grade v cap:ℕ) (width axis:Option ℕ)  (legal:Legal .separate G.graphDegree width axis grade v 2432 cap)
    (limit:f.natDegree≤grade) (seed:K1_14_4.seedDegree f≤v)
    (trueWidth:∀u,width=some u→K1_14_2_2_2_1.seedDegree N.poly≤u)
    (trueAxis:∀u,axis=some u→PadeNativeQuotient.axis N.poly 1≤u)
    (lo:2412≤M.overhead.toNat) (hi:M.overhead.toNat≤2432)
    (nodeGuard:NodeGuard .separate (RawPhysicalDegree.weight (131071-M.overhead.toNat) (131071-M.overhead.toNat-1) phys.raw) cap)
    (nodes:∀i:I,(poleProduct D).eval (algebraMap K L (K1.node i))≠0)
    (res:∀z∈T,MarkResidues D (M.label z) (F.scalar z)):
    T.card≤(EarlyJoinBridgePriceMethod.rates .separate 133503 G.graphDegree (width.getD 0) (axis.getD 0) grade v).pay f:=by
  classical
  let d:=133503
  have ph:131071+M.overhead≤(d:ℤ):=degree_bound hi
  have dp:0<d:=by decide
  have gap:d<179720:=by decide
  have tame:d<p:=by decide
  have age:0<M.overhead.toNat:=(by decide:0<2412).trans_le lo
  have bounds (yes:width.isSome=true):∀j k,((N.poly.coeff j).coeff k).totalDegree≤width.getD 0:=
    (K1_14_2_2_2_1.seedDegree_le N.poly (width.getD 0)).mp (trueWidth _ (selected yes))
  have laws z (hz:z∈T):Checkpoint.MidJoinStockWords.WordRates.law F N z:=by
    obtain ⟨q,_,owned,atQ⟩:=owners z hz;exact NativeGraphMarks.mark_law N gp owned atQ
  have on z (hz:z∈T):Checkpoint.MidJoinStockWords.WordRates.ev F z f=0:=by
    have root:=roots z hz
    rw [Polynomial.eval_map] at root
    exact root
  obtain ⟨big,yes,thin,char⟩:=legal
  have point:=trueAxis (axis.getD 0) (selected thin)
  have one:∀j k,((N.poly.coeff j).coeff k).degreeOf 1≤axis.getD 0:=(PadeNativeQuotient.axis_le ..).mp point
  exact (EarlyJoinBridgePriceMethod.nonlinear F sub N gp big char (bounds yes) one ph dp gap tame prim.ne_zero laws on grade v).2.1

end
end Research6969.EarlyJoinBridgeOnTariff
end Z6969Source2559

section Z6969Source2560
set_option autoImplicit true
set_option Elab.async false
namespace Research6969.EarlyJoinBridgeOnTariff
noncomputable section
open K1 (K I p)
open K1_14 (Jet Equation FX L Seeds jetAt atX graphEval)
open K1_14_1 (PoleData CRTLift MarkResidues poleProduct)
open K1_14_3 (Surface SeedField)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open EarlyJoinBridgePriceMethod (Mode Rate)
open Finset Polynomial
open scoped Classical Differential
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000

theorem node_marks {u del} {M:P1.ModelAt 33775 u del} {Γ T:Finset K} (F:P1.FamilyAt 179720 M Γ)
    (sub:T⊆Γ) {D:PoleData M.overhead.toNat} (Crt:CRTLift D) {G:Pade.Row SeedField} (N:Native G)
    (gp:G.primitive) (phys:HelperPhysicalModel.Model Crt N.poly)
    {parents:Finset Surface} (owners:NativeAffineRows.Owned F T parents N)
    {f:Equation} (prim:f.IsPrimitive) (sep:(f.map (algebraMap Seeds SeedField)).Separable)
    (roots:∀z∈T,(f.map (graphEval (M.label z))).eval (atX (F.scalar z))=0)
    (grade v cap:ℕ) (width axis:Option ℕ) (fee:ℕ) (legal:Legal (.node fee) G.graphDegree width axis grade v 2432 cap)
    (limit:f.natDegree≤grade) (seed:K1_14_4.seedDegree f≤v)
    (trueWidth:∀u,width=some u→K1_14_2_2_2_1.seedDegree N.poly≤u)
    (trueAxis:∀u,axis=some u→PadeNativeQuotient.axis N.poly 1≤u)
    (lo:2412≤M.overhead.toNat) (hi:M.overhead.toNat≤2432)
    (nodeGuard:NodeGuard (.node fee) (RawPhysicalDegree.weight (131071-M.overhead.toNat) (131071-M.overhead.toNat-1) phys.raw) cap)
    (nodes:∀i:I,(poleProduct D).eval (algebraMap K L (K1.node i))≠0)
    (res:∀z∈T,MarkResidues D (M.label z) (F.scalar z)):
    T.card≤(EarlyJoinBridgePriceMethod.rates (.node fee) 133503 G.graphDegree (width.getD 0) (axis.getD 0) grade v).pay f:=by
  classical
  let d:=133503
  have ph:131071+M.overhead≤(d:ℤ):=degree_bound hi
  have dp:0<d:=by decide
  have gap:d<179720:=by decide
  have tame:d<p:=by decide
  have age:0<M.overhead.toNat:=(by decide:0<2412).trans_le lo
  have bounds (yes:width.isSome=true):∀j k,((N.poly.coeff j).coeff k).totalDegree≤width.getD 0:=
    (K1_14_2_2_2_1.seedDegree_le N.poly (width.getD 0)).mp (trueWidth _ (selected yes))
  obtain ⟨q,yes,char,ok⟩:=legal
  have pay:=Checkpoint.EarlyJoinNode.family F sub rfl age hi (by decide) phys (EarlyJoinBridgeOrdinaryCell.native_prime N gp) (NativeGraphMarks.slope_degree N gp)
    ((HelperWeightCap.native_degree N gp).trans q) char (bounds yes) nodes res
    (fun z hz=>by obtain ⟨q,_,hit,mark⟩:=owners z hz;exact mark _ hit) nodeGuard ok
  simpa only [EarlyJoinBridgePriceMethod.rates,EarlyJoinBridgePriceMethod.Rate.pay,Nat.zero_mul,Nat.add_zero] using pay

end
end Research6969.EarlyJoinBridgeOnTariff
end Z6969Source2560

section Z6969Source2561
set_option autoImplicit true
set_option Elab.async false
namespace Research6969.EarlyJoinBridgeOnTariff
noncomputable section
open K1 (K I p)
open K1_14 (Jet Equation FX L Seeds jetAt atX graphEval)
open K1_14_1 (PoleData CRTLift MarkResidues poleProduct)
open K1_14_3 (Surface SeedField)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open EarlyJoinBridgePriceMethod (Mode Rate)
open Finset Polynomial
open scoped Classical Differential
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000

theorem on_marks {u del} {M:P1.ModelAt 33775 u del} {Γ T:Finset K} (F:P1.FamilyAt 179720 M Γ)
    (sub:T⊆Γ) {D:PoleData M.overhead.toNat} (Crt:CRTLift D) {G:Pade.Row SeedField} (N:Native G)
    (gp:G.primitive) (phys:HelperPhysicalModel.Model Crt N.poly)
    {parents:Finset Surface} (owners:NativeAffineRows.Owned F T parents N)
    {f:Equation} (prim:f.IsPrimitive) (sep:(f.map (algebraMap Seeds SeedField)).Separable)
    (roots:∀z∈T,(f.map (graphEval (M.label z))).eval (atX (F.scalar z))=0)
    (grade v cap:ℕ) (width axis:Option ℕ) (how:Mode) (legal:Legal how G.graphDegree width axis grade v 2432 cap)
    (limit:f.natDegree≤grade) (seed:K1_14_4.seedDegree f≤v)
    (trueWidth:∀u,width=some u→K1_14_2_2_2_1.seedDegree N.poly≤u)
    (trueAxis:∀u,axis=some u→PadeNativeQuotient.axis N.poly 1≤u)
    (lo:2412≤M.overhead.toNat) (hi:M.overhead.toNat≤2432)
    (nodeGuard:NodeGuard how (RawPhysicalDegree.weight (131071-M.overhead.toNat) (131071-M.overhead.toNat-1) phys.raw) cap)
    (nodes:∀i:I,(poleProduct D).eval (algebraMap K L (K1.node i))≠0)
    (res:∀z∈T,MarkResidues D (M.label z) (F.scalar z)):
    T.card≤(EarlyJoinBridgePriceMethod.rates how 133503 G.graphDegree (width.getD 0) (axis.getD 0) grade v).pay f:=by
  cases how with
  | marked=>exact marked_marks F sub Crt N gp phys owners prim sep roots grade v cap width axis legal limit seed trueWidth trueAxis lo hi nodeGuard nodes res
  | markedAxis=>exact markedAxis_marks F sub Crt N gp phys owners prim sep roots grade v cap width axis legal limit seed trueWidth trueAxis lo hi nodeGuard nodes res
  | affine=>exact affine_marks F sub Crt N gp phys owners prim sep roots grade v cap width axis legal limit seed trueWidth trueAxis lo hi nodeGuard nodes res
  | surface=>exact surface_marks F sub Crt N gp phys owners prim sep roots grade v cap width axis legal limit seed trueWidth trueAxis lo hi nodeGuard nodes res
  | ambient=>exact ambient_marks F sub Crt N gp phys owners prim sep roots grade v cap width axis legal limit seed trueWidth trueAxis lo hi nodeGuard nodes res
  | separate=>exact separate_marks F sub Crt N gp phys owners prim sep roots grade v cap width axis legal limit seed trueWidth trueAxis lo hi nodeGuard nodes res
  | node fee=>exact node_marks F sub Crt N gp phys owners prim sep roots grade v cap width axis fee legal limit seed trueWidth trueAxis lo hi nodeGuard nodes res

end
end Research6969.EarlyJoinBridgeOnTariff
end Z6969Source2561

section Z6969Source2562
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeDistinctPaymentCharges
open EarlyJoinBridgePairCell (Row)
open EarlyJoinBridgePairPrices (Decision)
open EarlyJoinBridgeNormalPacket.NormalCatalogue (rescueBook)
set_option Elab.async false
set_option maxRecDepth 2000
attribute [local irreducible] EarlyJoinBridgeRescuePrice.ticket EarlyJoinBridgePairPrices.sx EarlyJoinBridgePairPrices.sy
  EarlyJoinBridgePairPrices.crossCharge EarlyJoinBridgeNormalPacket.NormalCatalogue.rescueBook

theorem nodeCharge {b : Row} {i : Fin 18} {p₀ : Decision}
    (mode : p₀.rescue = .intersection) (node : EarlyJoinBridgePairPrices.modeNode p₀.main = true) :
    EarlyJoinBridgePairPrices.rescueCharge b i p₀ =
      EarlyJoinBridgeRescuePrice.ticket (rescueBook i) b.off (EarlyJoinBridgePairPrices.sx i) EarlyJoinBridgePairPrices.sy := by
  unfold EarlyJoinBridgePairPrices.rescueCharge
  rw [mode]
  change _ + (if EarlyJoinBridgePairPrices.modeNode p₀.main=true then 0 else EarlyJoinBridgePairPrices.crossCharge b i) = _
  rw [if_pos node, Nat.add_zero]


theorem graphCharge {b : Row} {i : Fin 18} {p₀ : Decision}
    (mode : p₀.rescue = .intersection) (node : ¬ EarlyJoinBridgePairPrices.modeNode p₀.main = true) :
    EarlyJoinBridgePairPrices.rescueCharge b i p₀ =
      EarlyJoinBridgeRescuePrice.ticket (rescueBook i) b.off (EarlyJoinBridgePairPrices.sx i) EarlyJoinBridgePairPrices.sy+EarlyJoinBridgePairPrices.crossCharge b i := by
  unfold EarlyJoinBridgePairPrices.rescueCharge
  rw [mode]
  change _ + (if EarlyJoinBridgePairPrices.modeNode p₀.main=true then 0 else EarlyJoinBridgePairPrices.crossCharge b i) = _
  rw [if_neg node]

end Research6969.EarlyJoinBridgeDistinctPaymentCharges
end Z6969Source2562

section Z6969Source2563
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeDistinctPaymentRescue
noncomputable section

open K1 (p)
open Research6966
open EarlyJoinBridgeHighPackets (State)
open EarlyJoinBridgeNormalGeometry (Geometry nativeHelper)
open EarlyJoinBridgePairCell (Row)
open EarlyJoinBridgePairPrices (Decision)
open EarlyJoinBridgeNormalPacket.NormalCatalogue (rescueBook seed)
open EarlyJoinBridgePairedMarks (rescueLabels)
open Polynomial
open scoped Classical

set_option Elab.async false
set_option maxRecDepth 13000
set_option maxHeartbeats 2500000
attribute [local irreducible] EarlyJoinBridgeHeightRates.side EarlyJoinBridgeHeightRates.ordinate EarlyJoinBridgeRescuePrice.ticket
  EarlyJoinBridgeNormalPacket.NormalCatalogue.rescueBook

private theorem wholeCharge {b : Row} {i : Fin 18} {p₀ : Decision}
    (mode : p₀.rescue = .whole) :
    EarlyJoinBridgePairPrices.rescueCharge b i p₀ =
      EarlyJoinBridgeRescuePrice.ticket (rescueBook i) (b.off+b.cross) (EarlyJoinBridgePairPrices.sx i) EarlyJoinBridgePairPrices.sy := by
  rw [EarlyJoinBridgePairPrices.rescueCharge, mode]

theorem whole {i} (s : State i) (b : Row) (z : Geometry s) (p₀ : Decision)
    (mode : p₀.rescue = .whole) (cap : z.pairData.rescueFull.natDegree≤b.off+b.cross)
    (small : b.off+b.cross<64)
    (safe : (2*(b.off+b.cross)-1)*(rescueBook i).seedMass<p) :
    (rescueLabels s.pair).card≤(rescueBook i).ordinateCredit*z.pairData.rescueFull.natDegree+
      (rescueBook i).seedCredit*K1_14_4.seedDegree z.pairData.rescueFull+EarlyJoinBridgePairPrices.rescueCharge b i p₀ := by
  have degree := EarlyJoinBridgeNormalGeometry.helper_degree s
  have pos : 0<seed i := Nat.zero_lt_succ _
  have result := EarlyJoinBridgeRescueComparison.full s.pair (nativeHelper s) s.native z.pairData
    (PhysicalHelperTariff.primitive s.prime s.slope) rfl degree.ge pos (EarlyJoinBridgeNormalGeometry.helper_cap s)
    (EarlyJoinBridgeOnTariff.degree_bound s.higher) (by decide) (by decide) (by decide)
    (s.higher.trans (by decide)) cap small safe
  rw [degree,EarlyJoinBridgeHeightRates.side_eq,EarlyJoinBridgeHeightRates.ordinate_eq 133503 _ (by decide)] at result
  rw [wholeCharge mode]
  exact result

theorem outside {i} (s : State i) (b : Row) (h : EarlyJoinBridgePairCell.Facts s b) (z : Geometry s)
    (small : b.off+b.cross<64)
    (safe : (2*(b.off+b.cross)-1)*(rescueBook i).seedMass<p) :
    z.pairData.rescue.offLabels.card≤(rescueBook i).ordinateCredit*z.pairData.rescueFull.natDegree+
      (rescueBook i).seedCredit*K1_14_4.seedDegree z.pairData.rescueFull+
        EarlyJoinBridgeRescuePrice.ticket (rescueBook i) b.off (EarlyJoinBridgePairPrices.sx i) EarlyJoinBridgePairPrices.sy := by
  have offRes : z.pairData.rescue.offEq.natDegree≤b.off :=
    (natDegree_le_of_dvd z.pairData.rescueOff_dvd z.offProduct.primitive.ne_zero).trans (by
      have no:=z.offCap;rw [h.control,h.degree] at no;exact no)
  have le : b.off≤b.off+b.cross := Nat.le_add_right _ _
  have sR : (2*b.off-1)*(rescueBook i).seedMass<p :=
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 le) _)).trans_lt safe
  have degree := EarlyJoinBridgeNormalGeometry.helper_degree s
  have pos : 0<seed i := Nat.zero_lt_succ _
  have result := EarlyJoinBridgeRescueComparison.outside s.pair (nativeHelper s) s.native z.pairData
    (PhysicalHelperTariff.primitive s.prime s.slope) rfl degree.ge pos (EarlyJoinBridgeNormalGeometry.helper_cap s)
    (EarlyJoinBridgeOnTariff.degree_bound s.higher) (by decide) (by decide) (by decide)
    (s.higher.trans (by decide)) offRes (le.trans_lt small) sR
  rw [degree,EarlyJoinBridgeHeightRates.side_eq,EarlyJoinBridgeHeightRates.ordinate_eq 133503 _ (by decide)] at result
  exact result


end
end Research6969.EarlyJoinBridgeDistinctPaymentRescue
end Z6969Source2563

section Z6969Source2564
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeDistinctPaymentRescue
noncomputable section

open K1 (p)
open Research6966
open EarlyJoinBridgeHighPackets (State)
open EarlyJoinBridgeNormalGeometry (Geometry nativeHelper)
open EarlyJoinBridgePairCell (Row)
open EarlyJoinBridgePairPrices (Decision)
open EarlyJoinBridgeNormalPacket.NormalCatalogue (rescueBook seed)
open EarlyJoinBridgePairedMarks (rescueLabels)
open Polynomial
open scoped Classical

set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000
attribute [local irreducible] EarlyJoinBridgeHeightRates.side EarlyJoinBridgeHeightRates.ordinate EarlyJoinBridgeRescuePrice.ticket
  EarlyJoinBridgeNormalPacket.NormalCatalogue.rescueBook

private theorem node_rescue_count (n a b x y ticket cost : ℕ) (split : a+b=n)
    (off : b≤x+y+ticket) (eq : cost=ticket) : n≤a+x+y+cost := by omega

theorem node_rescue {i} (s : State i) (b : Row) (h : EarlyJoinBridgePairCell.Facts s b) (z : Geometry s)
    (p₀ : Decision) (mode : p₀.rescue = .intersection) (node : EarlyJoinBridgePairPrices.modeNode p₀.main = true)
    (small : b.off+b.cross<64) (safe : (2*(b.off+b.cross)-1)*(rescueBook i).seedMass<p) :
    (rescueLabels s.pair).card≤z.pairData.rescue.onLabels.card+
      (rescueBook i).ordinateCredit*z.pairData.rescueFull.natDegree+
      (rescueBook i).seedCredit*K1_14_4.seedDegree z.pairData.rescueFull+EarlyJoinBridgePairPrices.rescueCharge b i p₀ := by
  have cost := EarlyJoinBridgeDistinctPaymentCharges.nodeCharge (b:=b) (i:=i) mode node
  exact node_rescue_count
    (rescueLabels s.pair).card z.pairData.rescue.onLabels.card z.pairData.rescue.offLabels.card
    ((rescueBook i).ordinateCredit*z.pairData.rescueFull.natDegree)
    ((rescueBook i).seedCredit*K1_14_4.seedDegree z.pairData.rescueFull)
    (EarlyJoinBridgeRescuePrice.ticket (rescueBook i) b.off (EarlyJoinBridgePairPrices.sx i) EarlyJoinBridgePairPrices.sy)
    (EarlyJoinBridgePairPrices.rescueCharge b i p₀) z.pairData.rescue.size (outside s b h z small safe) cost


end
end Research6969.EarlyJoinBridgeDistinctPaymentRescue
end Z6969Source2564

section Z6969Source2565
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeDistinctPaymentRescue
noncomputable section

open K1 (p)
open Research6966
open EarlyJoinBridgeHighPackets (State)
open EarlyJoinBridgeNormalGeometry (Geometry nativeHelper)
open EarlyJoinBridgePairCell (Row)
open EarlyJoinBridgePairPrices (Decision)
open EarlyJoinBridgeNormalPacket.NormalCatalogue (rescueBook seed)
open EarlyJoinBridgePairedMarks (rescueLabels)
open Polynomial
open scoped Classical

set_option Elab.async false
set_option maxRecDepth 13000
set_option maxHeartbeats 2500000
attribute [local irreducible] EarlyJoinBridgeHeightRates.side EarlyJoinBridgeHeightRates.ordinate EarlyJoinBridgeRescuePrice.ticket
  EarlyJoinBridgeNormalPacket.NormalCatalogue.rescueBook

private theorem graph_rescue_count (n a b x y ticket cross cost : ℕ) (split : a+b=n)
    (off : b≤x+y+ticket) (on : a≤cross) (eq : cost=ticket+cross) : n≤x+y+cost := by omega

theorem graph_rescue {i} (s : State i) (b : Row) (h : EarlyJoinBridgePairCell.Facts s b) (z : Geometry s)
    (p₀ : Decision) (mode : p₀.rescue = .intersection) (node : ¬ EarlyJoinBridgePairPrices.modeNode p₀.main = true)
    (different : GraphIntersection.determinant (nativeHelper s) s.native≠0) (given : b.seedHi.isSome=true)
    (small : b.off+b.cross<64) (safe : (2*(b.off+b.cross)-1)*(rescueBook i).seedMass<p) :
    (rescueLabels s.pair).card≤(rescueBook i).ordinateCredit*z.pairData.rescueFull.natDegree+
      (rescueBook i).seedCredit*K1_14_4.seedDegree z.pairData.rescueFull+EarlyJoinBridgePairPrices.rescueCharge b i p₀ := by
  have bound:=(K1_14_2_2_2_1.seedDegree_le ..).mp (h.seedHigh _ (EarlyJoinBridgeOnTariff.selected given))
  have positive:0<s.graph.graphDegree:=by
    unfold Pade.Row.graphDegree
    exact (Nat.zero_lt_succ _).trans_le (le_max_left ..)
  have degree := EarlyJoinBridgeNormalGeometry.helper_degree s
  have pos : 0<seed i := Nat.zero_lt_succ _
  have inter:=EarlyJoinBridgeRescueComparison.intersection s.pair (nativeHelper s) s.native z.pairData
    (PhysicalHelperTariff.primitive s.prime s.slope) s.gp rfl degree.ge positive pos
    (EarlyJoinBridgeNormalGeometry.helper_cap s) bound different (EarlyJoinBridgeOnTariff.degree_bound s.higher)
    (by decide) (by decide) (by decide)
  rw [degree,h.degree,EarlyJoinBridgeHeightRates.side_eq,EarlyJoinBridgeHeightRates.ordinate_eq 133503 _ (by decide)] at inter
  have cross : z.pairData.rescue.onLabels.card≤EarlyJoinBridgePairPrices.crossCharge b i := by
    rw [EarlyJoinBridgePairPrices.crossCharge,EarlyJoinBridgePairCell.Row.cross,EarlyJoinBridgePairPrices.sx,EarlyJoinBridgePairPrices.sy]
    exact inter
  have cost := EarlyJoinBridgeDistinctPaymentCharges.graphCharge (b:=b) (i:=i) mode node
  exact graph_rescue_count
    (rescueLabels s.pair).card z.pairData.rescue.onLabels.card z.pairData.rescue.offLabels.card
    ((rescueBook i).ordinateCredit*z.pairData.rescueFull.natDegree)
    ((rescueBook i).seedCredit*K1_14_4.seedDegree z.pairData.rescueFull)
    (EarlyJoinBridgeRescuePrice.ticket (rescueBook i) b.off (EarlyJoinBridgePairPrices.sx i) EarlyJoinBridgePairPrices.sy)
    (EarlyJoinBridgePairPrices.crossCharge b i) (EarlyJoinBridgePairPrices.rescueCharge b i p₀)
    z.pairData.rescue.size (outside s b h z small safe) cross cost


end
end Research6969.EarlyJoinBridgeDistinctPaymentRescue
end Z6969Source2565

section Z6969Source2566
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeDistinctPaymentNode
noncomputable section
open K1_14 (jetAt)
open Research6966
open EarlyJoinBridgeHighPackets (State)
open EarlyJoinBridgeNormalGeometry (Geometry)
open EarlyJoinBridgePairCell (Row)
open EarlyJoinBridgePairPrices (Decision)
open EarlyJoinBridgeNormalPacket.NormalCatalogue (mainBook)
open Finset
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 13000
attribute [local irreducible] EarlyJoinBridgeNormalPacket.NormalCatalogue.mainBook

private theorem node_mode (m : EarlyJoinBridgePriceMethod.Mode) (h : EarlyJoinBridgePairPrices.modeNode m = true) :
    ∃ fee, m = .node fee := by
  cases m <;> cases h; exact ⟨_,rfl⟩


theorem pays {i} (s : State i) (b : Row) (h : EarlyJoinBridgePairCell.Facts s b) (z : Geometry s) (p₀ : Decision)
    (node : EarlyJoinBridgePairPrices.modeNode p₀.main = true)
    (legal : EarlyJoinBridgeOnTariff.Legal p₀.main b.graph b.seedHi b.axisHi (b.gm i) (mainBook i).seedMass 2432 p₀.cutoff)
    (nodeGuard : EarlyJoinBridgeOnTariff.NodeGuard p₀.main (EarlyJoinBridgeNormalGeometry.weight s) p₀.cutoff) :
    z.pairData.main.onLabels.card+z.pairData.rescue.onLabels.card≤
      (EarlyJoinBridgePairPrices.primaryRate b i p₀).pay z.pairData.main.onEq := by
  let C := z.pairData
  obtain ⟨fee,which⟩ := node_mode p₀.main node
  rw [which] at legal nodeGuard
  obtain ⟨q,yes,char,ok⟩:=legal
  let U:=C.main.onLabels∪C.rescue.onLabels
  have sub:U⊆s.labels:=by
    intro y hy
    exact (mem_union.mp hy).elim (fun l=>EarlyJoinBridgePairedMarks.main_sub s.pair (C.main.onSub l))
      (fun r=>EarlyJoinBridgePairedMarks.rescue_sub s.pair (C.rescue.onSub r))
  have hit y (hy:y∈U):jetAt s.native.poly (s.model.label y) (s.F.scalar y)=0:=by
    rcases mem_union.mp hy with m|r
    · obtain ⟨q,hq,atQ⟩:=C.main.onMarks y m;exact atQ s.native.poly (mem_filter.mp hq).2
    · obtain ⟨q,hq,atQ⟩:=C.rescue.onMarks y r;exact atQ s.native.poly (mem_filter.mp hq).2
  have count:=Checkpoint.EarlyJoinNode.family s.F sub rfl ((by decide:0<2412).trans_le s.lower) s.higher (by decide)
    s.physical (EarlyJoinBridgeOrdinaryCell.native_prime s.native s.gp) (NativeGraphMarks.slope_degree s.native s.gp)
    ((HelperWeightCap.native_degree s.native s.gp).trans (h.degree.trans q)) char
    ((K1_14_2_2_2_1.seedDegree_le ..).mp (h.seedHigh _ (EarlyJoinBridgeOnTariff.selected yes)))
    s.nodes (fun y hy=>s.residues y (sub hy)) hit nodeGuard ok
  have dis:Disjoint C.main.onLabels C.rescue.onLabels:=Finset.disjoint_left.mpr (fun y hm hr=>
    (EarlyJoinBridgePairedMarks.main s.pair (C.main.onSub hm)).1 (EarlyJoinBridgePairedMarks.rescue s.pair (C.rescue.onSub hr)).1)
  change (C.main.onLabels∪C.rescue.onLabels).card≤fee at count
  rw [card_union_of_disjoint dis] at count
  simpa only [EarlyJoinBridgePairPrices.primaryRate,which,EarlyJoinBridgePriceMethod.rates,EarlyJoinBridgePriceMethod.Rate.pay,Nat.zero_mul,Nat.add_zero] using count

end
end Research6969.EarlyJoinBridgeDistinctPaymentNode
end Z6969Source2566

section Z6969Source2567
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeConfirmedDistinct
noncomputable section
open K1 (K I p)
open K1_14 (Equation FX atX jetAt)
open K1_14_2_2_2_1 (seedDegree)
open Lower6960.Mid6971RescueGeometry (word)
open Research6966
open EarlyJoinBridgeHighPackets (State)
open EarlyJoinBridgeNormalGeometry (Geometry helper nativeHelper)
open EarlyJoinBridgePairCell (Row)
open EarlyJoinBridgePairPrices (Decision)
open EarlyJoinBridgeNormalPacket.NormalCatalogue (mainBook rescueBook savedMainGrade seed)
open EarlyJoinBridgePairedMarks (mainLabels rescueLabels)
open Finset Polynomial
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 13000
set_option Elab.async false
attribute [local irreducible] EarlyJoinBridgeGraphLedger.excess EarlyJoinBridgeHeightRates.side EarlyJoinBridgeHeightRates.ordinate
  EarlyJoinBridgeNormalPacket.NormalCatalogue.mainBook EarlyJoinBridgeNormalPacket.NormalCatalogue.rescueBook
  EarlyJoinBridgeNormalPacket.NormalCatalogue.savedMainGrade EarlyJoinBridgePairPrices.primaryRate EarlyJoinBridgeRescuePrice.ticket

theorem proves {i} (s:State i) (b:Row) (h:EarlyJoinBridgePairCell.Facts s b) (z:Geometry s) (p₀:Decision)
    (different:GraphIntersection.determinant (nativeHelper s) s.native≠0) (pay:EarlyJoinBridgePairPrices.distinctOK b i p₀)
    (room:3≤savedMainGrade i) (small:b.off+b.cross<64)
    (safeM:(2*b.off-1)*(mainBook i).seedMass<p) (safeR:(2*(b.off+b.cross)-1)*(rescueBook i).seedMass<p)
    (nodeGuard:EarlyJoinBridgeOnTariff.NodeGuard p₀.main (EarlyJoinBridgeNormalGeometry.weight s) p₀.cutoff):
    s.labels.card≤EarlyJoinBridgeCertifiedCell.target := by
  classical
  let C:=z.pairData
  obtain ⟨rg,lg⟩:=EarlyJoinBridgePairCell.distinct_bounds s b h z different
  obtain ⟨g,v,x,o⟩:=EarlyJoinBridgePairCell.primary_bounds s b h z
  rcases pay with impossible|⟨legal,okay,cash⟩
  · exact (Nat.not_lt_of_ge (lg.trans (g.trans (min_le_right ..))) impossible).elim
  let rate:=EarlyJoinBridgePairPrices.primaryRate b i p₀
  have owner:=EarlyJoinBridgeOwnedTariffs.owners s.F s.native C.main
  have actualLegal:EarlyJoinBridgeOnTariff.Legal p₀.main s.graph.graphDegree b.seedHi b.axisHi (b.gm i) (mainBook i).seedMass 2432 p₀.cutoff:=by
    rw [h.degree];exact legal
  have nativeFee:(C.main.onLabels).card≤rate.pay C.main.onEq:=by
    have counted:=EarlyJoinBridgeOnTariff.on_marks s.F (C.main.onSub.trans (EarlyJoinBridgePairedMarks.main_sub s.pair)) s.crt s.native s.gp s.physical owner
      C.main.onProduct.primitive C.main.onProduct.separable (EarlyJoinBridgeGraphPartition.labels_root C.main).1 (b.gm i)
      (mainBook i).seedMass p₀.cutoff b.seedHi b.axisHi p₀.main actualLegal g (v.trans (min_le_right ..))
      h.seedHigh h.axisHigh s.lower s.higher nodeGuard s.nodes
      (fun y hy=>s.residues y (EarlyJoinBridgePairedMarks.main_sub s.pair (C.main.onSub hy)))
    rw [h.degree] at counted
    simpa only [rate,EarlyJoinBridgePairPrices.primaryRate] using counted
  have endBound (extra:ℕ) (pays:C.main.onLabels.card+extra≤rate.pay C.main.onEq)
      (res:(rescueLabels s.pair).card≤extra+(rescueBook i).ordinateCredit*C.rescueFull.natDegree+
        (rescueBook i).seedCredit*K1_14_4.seedDegree C.rescueFull+EarlyJoinBridgePairPrices.rescueCharge b i p₀) :
      s.labels.card≤EarlyJoinBridgeCertifiedCell.target:=by
    have raw:(C.main.onLabels.card:ℤ)+extra≤rate.cash+rate.y*(C.main.onEq.natDegree:ℤ)+
        rate.seed*(K1_14_4.seedDegree C.main.onEq:ℤ)+rate.axis*(KoalaRect.axisDegree C.main.onEq 1:ℤ):=by
      unfold EarlyJoinBridgePriceMethod.Rate.pay at pays
      exact_mod_cast pays
    have bound:=EarlyJoinBridgeDistinctCore.shared_invoice s.pair s.native C extra
      (off:=b.off) (low:=b.loPrimary) (hi:=b.gm i) (seedMax:=b.vm i) (axisMax:=(b.cap i).axis)
      (s.higher.trans (by decide))
      (s.mainGrade ▸ room) ((Nat.le_add_right ..).trans_lt small) safeM o lg g v x
      ((savedMainGrade i)^2+rate.cash:ℕ) rate.y rate.seed rate.axis (by positivity) (by
        push_cast;have positive:(0:ℤ)≤((savedMainGrade i:ℤ)^2):=sq_nonneg _;linarith only [raw,positive])
      (EarlyJoinBridgePairPrices.rescueCharge b i p₀) res
    rw [s.mainGrade] at bound
    unfold EarlyJoinBridgePairPrices.primaryCharge at cash
    exact Int.ofNat_le.mp (bound.trans cash)
  cases mode:p₀.rescue with
  | whole =>
    refine endBound 0 (by simpa only [Nat.add_zero] using nativeFee) ?_
    rw [Nat.zero_add]
    exact EarlyJoinBridgeDistinctPaymentRescue.whole s b z p₀ mode rg small safeR
  | intersection =>
    rw [mode] at okay
    by_cases node : EarlyJoinBridgePairPrices.modeNode p₀.main=true
    · exact endBound C.rescue.onLabels.card (EarlyJoinBridgeDistinctPaymentNode.pays s b h z p₀ node legal nodeGuard)
        (EarlyJoinBridgeDistinctPaymentRescue.node_rescue s b h z p₀ mode node small safeR)
    · refine endBound 0 (by simpa only [Nat.add_zero] using nativeFee) ?_
      rw [Nat.zero_add]
      exact EarlyJoinBridgeDistinctPaymentRescue.graph_rescue s b h z p₀ mode node different
        (okay.resolve_left node) small safeR

end
end Research6969.EarlyJoinBridgeConfirmedDistinct
end Z6969Source2567

section Z6969Source2568
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeConfirmedSame
noncomputable section
open K1 (I p)
open K1_14 (Equation atX jetAt)
open K1_14_2_2_2_1 (seedDegree)
open Lower6960.Mid6971RescueGeometry (word)
open Research6966
open EarlyJoinBridgeHighPackets (State)
open EarlyJoinBridgeNormalGeometry (Geometry helper nativeHelper)
open EarlyJoinBridgePairCell (Row)
open EarlyJoinBridgePairPrices (Decision)
open EarlyJoinBridgeNormalPacket.NormalCatalogue (seed mainBook rescueBook savedMainGrade savedRescueGrade)
open EarlyJoinBridgePairedMarks (rescueLabels)
open Finset Polynomial
open scoped Classical Differential
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000

theorem proves {i} (s:State i) (b:Row) (h:EarlyJoinBridgePairCell.Facts s b) (z:Geometry s) (p₀:Decision)
    (same:GraphIntersection.determinant (nativeHelper s) s.native=0) (pay:EarlyJoinBridgePairPrices.sameOK b i p₀)
    (low:b.off<64) (safe:(2*b.off-1)*(mainBook i).seedMass<p)
    (nodeLow:∀fee,p₀.same=.node fee→EarlyJoinBridgeNormalGeometry.weight s<p₀.cutoff):s.labels.card≤EarlyJoinBridgeCertifiedCell.target:=by
  classical
  let A:=nativeHelper s
  let C:=z.pairData
  have gp:=PhysicalHelperTariff.primitive s.prime s.slope
  have d0:=EarlyJoinBridgeNormalGeometry.helper_degree s
  have original:A.poly=s.H:=rfl
  obtain ⟨mdiv,rdiv,sum⟩:=EarlyJoinBridgeSameCore.degrees s.pair A s.native C gp s.gp original same s.product z.onWitness.1 z.offProduct
  obtain ⟨gc,sc,_⟩:=EarlyJoinBridgePairCell.caps s b h z
  have rawOff:=z.offCap
  rw [h.control,h.degree] at rawOff
  have md:C.mainFull.natDegree≤b.off:=(natDegree_le_of_dvd mdiv z.offProduct.primitive.ne_zero).trans rawOff
  have rs:=JointProjection.measures C.rescuePr s.pair.bSrc s.pair.rescueActive s.pair.rescueOrigin
  have grade:C.rescueFull.natDegree≤b.gr i:=le_min
    ((natDegree_le_of_dvd rdiv z.onWitness.1.primitive.ne_zero).trans gc)
    ((rs.1.trans s.pair.rescueDegreeCap).trans_eq s.rescueGrade)
  have rv:K1_14_4.seedDegree C.rescueFull≤b.vr i:=le_min
    (((JointProjection.remainder (Or.inl z.onWitness.1) rdiv).2).trans sc) (rs.2.trans s.pair.boundsR)
  have lower:b.lowerGrade-b.off≤C.rescueFull.natDegree:=by have e:=h.gradeLow;omega
  have inc:=EarlyJoinBridgeSameCore.invoice s.pair s.native C (s.higher.trans (by decide)) low safe md lower grade rv
  have ph:131071+s.model.overhead≤(133503:ℤ):=EarlyJoinBridgeOnTariff.degree_bound s.higher
  cases tag:p₀.same with
  | impossible=>
    rw [EarlyJoinBridgePairPrices.sameOK,tag] at pay
    have ⟨de,wd⟩:=HelperGraph.same_degrees A s.native gp s.gp same
    have deg:b.graph=2:=h.degree.symm.trans (de.symm.trans d0)
    have seedEq:seedDegree s.native.poly=seed i:=wd.symm.trans s.helperSeed
    rcases pay with wrong|tooSmall|tooLarge|tooMany
    · exact (wrong deg).elim
    · exact (Nat.not_lt_of_ge (h.seedLow.trans_eq seedEq) tooSmall).elim
    · cases hs:b.seedHi with
      | none=>simp [hs] at tooLarge
      | some v=>
        have u:=h.seedHigh v hs
        simp only [hs] at tooLarge
        omega
    · have g:=grade.trans (min_le_right ..)
      omega
  | marked=>
    rw [EarlyJoinBridgePairPrices.sameOK,tag] at pay
    obtain ⟨small,char,paid⟩:=pay
    have count:=EarlyJoinBridgeThreeLedger.marked s.F (EarlyJoinBridgePairedMarks.rescue_sub s.pair) (s.higher.trans (by decide))
      C.rescuePr.primitive C.rescuePr.separable (grade.trans_lt small)
      ((Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 grade) _) rv).trans_lt char) (EarlyJoinBridgePairedMarks.native_rescue s.pair C.rescuePr)
    have rate:EarlyJoinBridgeThreeLedger.rate C.rescueFull.natDegree≤Near6969FactorPrice.rate (max 3 (b.gr i))+2*(b.gr i)-1:=
      (EarlyJoinBridgePriceMethod.rate_mono grade).trans (by unfold EarlyJoinBridgeThreeLedger.rate;split <;>omega)
    have bigger:=(Nat.add_le_add (Nat.mul_le_mul_right (K1_14_4.seedDegree C.rescueFull) (Nat.mul_le_mul_right K1.p rate))
        (EarlyJoinBridgePriceMethod.tail_mono grade))
    have nf:=(count.1.trans bigger).trans_eq (Nat.add_comm ..)
    have cd:=inc (EarlyJoinBridgeThreeLedger.tail (b.gr i)) 0 (JointLedger.coefficient (b.gr i)) (by
      simp only [Int.zero_mul,Int.add_zero];exact_mod_cast nf)
    exact_mod_cast cd.trans paid
  | surface=>
    rw [EarlyJoinBridgePairPrices.sameOK,tag] at pay
    have fit:179720≤Fintype.card I:=by rw [show Fintype.card I=262144 from Fintype.card_fin (2^18)];decide
    have sp:0<seed i:=by unfold seed;omega
    have sc:=NativeSurfaceCount.regular_equation s.F (EarlyJoinBridgePairedMarks.rescue_sub s.pair) C.rescuePr.primitive.ne_zero A gp d0.ge sp
      (EarlyJoinBridgeNormalGeometry.helper_cap s) ((K1_14_4.seedDegree_le_iff ..).mp le_rfl) ph (by decide:0<133503)
      (by decide) fit (by decide) (fun y hy=>(EarlyJoinBridgePairedMarks.rescue_law s.pair A gp original hy).1)
      (fun y hy=>by simpa [NonlinearMarkRows.evaluate,NativeSurfaceCount.label,K1_14.graphEval,Polynomial.eval_map] using EarlyJoinBridgePairedMarks.native_rescue s.pair C.rescuePr y hy)
      (fun y hy=>(EarlyJoinBridgePairedMarks.rescue_law s.pair A gp original hy).2)
    have amount:=NativeSurfaceCount.round_price (bad:=0) (g:=C.rescueFull.natDegree) (v:=K1_14_4.seedDegree C.rescueFull)
      (u:=seed i) (r:=(helper s).graphDegree-1) (d:=133503) (a:=179720) (n:=Fintype.card I) (by simpa using sc)
    change (rescueLabels s.pair).card≤0+C.rescueFull.natDegree*(Checkpoint.MidJoinStockWords.Rates.seedWeight 133503 (seed i))^2+
      2*K1_14_4.seedDegree C.rescueFull*Checkpoint.MidJoinStockWords.Rates.seedWeight 133503 (seed i)*Checkpoint.MidJoinStockWords.Rates.ordWeight 133503 ((helper s).graphDegree-1) at amount
    rw [d0,EarlyJoinBridgeHeightRates.side_eq,EarlyJoinBridgeHeightRates.ordinate_eq 133503 _ (by decide)] at amount
    have cd:=inc 0 ((EarlyJoinBridgePairPrices.sx i)^2:ℕ) (2*EarlyJoinBridgePairPrices.sx i*EarlyJoinBridgePairPrices.sy:ℕ) (by
      simp only [Int.zero_add]
      exact_mod_cast amount.trans_eq (by dsimp [EarlyJoinBridgePairPrices.sx,EarlyJoinBridgePairPrices.sy,EarlyJoinBridgePairPrices.d];ring))
    exact_mod_cast cd.trans pay
  | node fee=>
    rw [EarlyJoinBridgePairPrices.sameOK,tag] at pay
    obtain ⟨quad,yes,char,ok,paid⟩:=pay
    have cert:=Checkpoint.EarlyJoinNode.family s.F (EarlyJoinBridgePairedMarks.rescue_sub s.pair) rfl ((by decide:0<2412).trans_le s.lower) s.higher
      (by decide) s.physical (EarlyJoinBridgeOrdinaryCell.native_prime s.native s.gp) (NativeGraphMarks.slope_degree s.native s.gp)
      ((HelperWeightCap.native_degree s.native s.gp).trans (h.degree.trans quad)) char
      ((K1_14_2_2_2_1.seedDegree_le ..).mp (h.seedHigh _ (EarlyJoinBridgeOnTariff.selected yes))) s.nodes (fun z hz=>s.residues z (EarlyJoinBridgePairedMarks.rescue_sub s.pair hz))
      (by intro z hz
          let ev:K1_14.Jet→+*K1_14.FX:=eval₂RingHom (eval₂RingHom (K1_14.graphEval (s.model.label z)) (atX (s.F.scalar z))) (atX (s.F.scalar z).derivative)
          exact (HelperGraph.same_mark A s.native gp s.gp same ev).mp ((EarlyJoinBridgePairedMarks.rescue s.pair hz).1))
      (nodeLow fee tag) ok
    have cd:=inc fee 0 0 (by simp only [Int.zero_mul,Int.add_zero];exact_mod_cast cert)
    exact_mod_cast cd.trans paid

end
end Research6969.EarlyJoinBridgeConfirmedSame
end Z6969Source2568

section Z6969Source2569
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeThreeRule
open EarlyJoinBridgePairCell (Row)
open EarlyJoinBridgeNormalPacket.NormalCatalogue (mainBook rescueBook)
open EarlyJoinBridgeHighPackets (State)
open EarlyJoinBridgeNormalGeometry (Geometry nativeHelper)
open Research6966
open Finset
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000

def fee (b:Row) (n:Fin 18) (i k j:ℕ):ℤ:=
  let m:=mainBook n
  let r:=rescueBook n
  (m.fee:ℤ)+r.fee+EarlyJoinBridgeThreeLedger.debit (EarlyJoinBridgeThreeLedger.rate k*K1.p) (EarlyJoinBridgeThreeLedger.rate i)
    m.seedMass (b.vm n) (b.cap n).axis i k m.ordinateCredit m.seedCredit (EarlyJoinBridgeThreeLedger.tail i) (EarlyJoinBridgeThreeLedger.tail k)+
    EarlyJoinBridgeRescuePrice.ticket r j (EarlyJoinBridgePairPrices.sx n) EarlyJoinBridgePairPrices.sy

def check (b:Row) (n:Fin 18):Bool:=
  decide (b.upperGrade<64 ∧ (2*b.upperGrade-1)*(mainBook n).seedMass<K1.p ∧
      (2*b.upperGrade-1)*(rescueBook n).seedMass<K1.p) &&
  GradeTable.first (fun delta=>let grade:=b.lowerGrade+delta
    GradeTable.first (fun j=>GradeTable.first (fun k=>
      let i:=grade-(j+k)
      decide (j+k>grade ∨ i>b.gm n ∨ i<grade-b.off-b.cross ∨ fee b n i k j≤EarlyJoinBridgeCertifiedCell.target))
      (b.off+1)) (min (b.off+b.cross) grade+1)) (b.upperGrade+1-b.lowerGrade)

theorem proves {n} (s:State n) (b:Row) (h:EarlyJoinBridgePairCell.Facts s b) (ok:check b n=true)
    (z:Geometry s) (distinct:GraphIntersection.determinant (nativeHelper s) s.native≠0):
    s.labels.card≤EarlyJoinBridgeCertifiedCell.target:=by
  have ⟨guards,check⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨small,mg,rg⟩:=of_decide_eq_true guards
  let C:=z.pairData
  let i:=C.main.onEq.natDegree
  let k:=C.three.off.natDegree
  let j:=C.three.rescue.natDegree
  let grade:=s.f.natDegree
  have eBounds:b.lowerGrade≤grade ∧ grade≤b.upperGrade:=⟨h.gradeLow,h.gradeHigh⟩
  have tsum:i+k+j=grade:=C.three.total_grade
  obtain ⟨gu,gv,ax,k₀⟩:=EarlyJoinBridgePairCell.primary_bounds s b h z
  have kl:k≤b.off:=(Polynomial.natDegree_le_of_dvd C.three.off_dvd C.main.offProduct.primitive.ne_zero).trans k₀
  obtain ⟨jl,global⟩:=EarlyJoinBridgePairCell.distinct_total s b h z distinct
  have ju:j≤b.off+b.cross:=(Polynomial.natDegree_le_of_dvd C.three.rescue_dvd C.rescuePr.primitive.ne_zero).trans jl
  have un:0<EarlyJoinBridgeNormalPacket.NormalCatalogue.seed n:=by unfold EarlyJoinBridgeNormalPacket.NormalCatalogue.seed;omega
  have d0:=EarlyJoinBridgeNormalGeometry.helper_degree s
  have upper':i≤b.gm n:=gu
  have eg : grade-b.off-b.cross ≤ i := by
    change grade ≤ i+b.off+b.cross at global
    omega
  have pt:=GradeTable.entry check (i:=grade-b.lowerGrade) (by omega)
  rw [Nat.add_sub_of_le eBounds.1] at pt
  have pj:=GradeTable.entry pt (i:=j) (show j<min (b.off+b.cross) grade+1 by omega)
  have pk:=of_decide_eq_true (GradeTable.entry pj (i:=k) (show k<b.off+1 by omega))
  have cost:fee b n i k j≤EarlyJoinBridgeCertifiedCell.target:=by
    have sub:grade-(j+k)=i:=by omega
    rw [sub] at pk
    rcases pk with x|x|x|x
    · omega
    · omega
    · omega
    · exact x
  have ph:131071+s.model.overhead≤(133503:ℤ):=by have d:=s.higher;omega
  have amount:=EarlyJoinBridgeThreeInvoice.charge s.pair (nativeHelper s) s.native C (PhysicalHelperTariff.primitive s.prime s.slope)
    rfl d0.ge un (EarlyJoinBridgeNormalGeometry.helper_cap s) s.product (h.gradeHigh.trans_lt small)
    ((Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 h.gradeHigh) _)).trans_lt mg)
    ((Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 h.gradeHigh) _)).trans_lt rg)
    (s.higher.trans (by decide)) ph (by decide) (by decide) (by decide) gv ax
  rw [d0,EarlyJoinBridgeHeightRates.side_eq,EarlyJoinBridgeHeightRates.ordinate_eq 133503 _ (by decide)] at amount
  exact_mod_cast amount.trans cost

end Research6969.EarlyJoinBridgeThreeRule
end Z6969Source2569

section Z6969Source2570
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairProof
noncomputable section
open EarlyJoinBridgeHighPackets (State)
open EarlyJoinBridgeNormalGeometry (Geometry nativeHelper)
open EarlyJoinBridgePairCell (Row)
open EarlyJoinBridgePairPrices (Decision)
open scoped Classical
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def node (p:Decision):Bool:=
  EarlyJoinBridgePairPrices.modeNode p.main || match p.same with | .node _=>true | _=>false

theorem price {i} (s:State i) (b:Row) (p:Decision) (facts:EarlyJoinBridgePairCell.Facts s b)
    (cert:EarlyJoinBridgePairPrices.valid b i p) (weight:node p=true→EarlyJoinBridgeNormalGeometry.weight s<p.cutoff):
    s.labels.card≤EarlyJoinBridgeCertifiedCell.target:=by
  obtain ⟨_,room,small,mc,rc,dist,same⟩:=cert
  obtain ⟨z⟩:=EarlyJoinBridgeNormalGeometry.geometry s
  by_cases eq:GraphIntersection.determinant (nativeHelper s) s.native=0
  · apply EarlyJoinBridgeConfirmedSame.proves s b facts z p eq same ((Nat.le_add_right ..).trans_lt small) mc
    intro fee atNode
    apply weight
    simp only [node,atNode,Bool.or_true]
  · apply EarlyJoinBridgeConfirmedDistinct.proves s b facts z p eq dist room small mc rc
    cases h:p.main <;>simp only [EarlyJoinBridgeOnTariff.NodeGuard,true_iff] <;>try trivial
    apply weight
    simp [node,h,EarlyJoinBridgePairPrices.modeNode]

theorem three {i} (s:State i) (b:Row) (facts:EarlyJoinBridgePairCell.Facts s b) (checked:EarlyJoinBridgeThreeRule.check b i=true)
    (different:b.graph≠2):s.labels.card≤EarlyJoinBridgeCertifiedCell.target:=by
  obtain ⟨z⟩:=EarlyJoinBridgeNormalGeometry.geometry s
  apply EarlyJoinBridgeThreeRule.proves s b facts checked z
  intro same
  have eq:=(HelperGraph.same_degrees (nativeHelper s) s.native (Research6966.PhysicalHelperTariff.primitive s.prime s.slope) s.gp same).1
  exact different (facts.degree.symm.trans (eq.symm.trans (EarlyJoinBridgeNormalGeometry.helper_degree s)))

theorem excluded {i} (s:State i) (b:Row) (facts:EarlyJoinBridgePairCell.Facts s b)
    (impossible:(b.cap i).grade<b.lowerGrade-b.off):s.labels.card≤EarlyJoinBridgeCertifiedCell.target:=by
  obtain ⟨z⟩:=EarlyJoinBridgeNormalGeometry.geometry s
  obtain ⟨g,_,_⟩:=EarlyJoinBridgePairCell.caps s b facts z
  have off:=z.offCap
  rw [facts.control,facts.degree] at off
  have total:=z.wholeGrade
  have large:=facts.gradeLow
  unfold EarlyJoinBridgePairCell.Row.off at impossible
  omega

end
end Research6969.EarlyJoinBridgePairProof
end Z6969Source2570

section Z6969Source2571
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgePairLeaves
open EarlyJoinBridgePairRoute
open EarlyJoinBridgePairCell (Row)
open EarlyJoinBridgePairPrices (Decision)
open scoped Classical

theorem paired {i} (b:Row) (p:Decision) (result:EarlyJoinBridgePairPrices.valid b i p) (wh:Option ℕ)
    (use:EarlyJoinBridgePairProof.node p=true→wh=some p.cutoff) : Done i (of_row b wh):=by
  intro s h
  exact EarlyJoinBridgePairProof.price s b p (facts h) result (fun yes=>h.wh _ (use yes))

theorem three {i} (b:Row) (checked:EarlyJoinBridgeThreeRule.check b i=true) (different:b.graph≠2) (wh:Option ℕ):
    Done i (of_row b wh):=by
  intro s h
  exact EarlyJoinBridgePairProof.three s b (facts h) checked different

theorem excluded {i} (b:Row) (checked:(b.cap i).grade<b.lowerGrade-b.off) (wh:Option ℕ):
    Done i (of_row b wh):=by
  intro s h
  exact EarlyJoinBridgePairProof.excluded s b (facts h) checked

end Research6969.EarlyJoinBridgePairLeaves
end Z6969Source2571

end Merged_CP_EarlyJoinBridgePairInvoices

-- merge9 module CP_EarlyJoinBridgeStockPairs
section Merged_CP_EarlyJoinBridgeStockPairs

set_option Elab.async false

namespace Checkpoint.EarlyJoinBridgeStockAxis

def Run (P : ℕ → Prop) : ℕ → ℕ → Prop
  | _, 0 => True
  | lo, n+1 => P lo ∧ Run P (lo+1) n

theorem atIndex {P : ℕ → Prop} {lo n a : ℕ}
    (run : Run P lo n) (left : lo ≤ a) (right : a < lo+n) : P a := by
  induction n generalizing lo with
  | zero =>
    exact False.elim (Nat.not_lt_of_ge left (by simpa only [Nat.add_zero] using right))
  | succ n ih =>
    change P lo ∧ Run P (lo+1) n at run
    by_cases atStart : a = lo
    · subst a
      exact run.1
    · have next : lo+1 ≤ a := Nat.succ_le_of_lt (lt_of_le_of_ne left (Ne.symm atStart))
      have nextBound : a < lo+1+n := by
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using right
      exact ih run.2 next nextBound

end Checkpoint.EarlyJoinBridgeStockAxis
namespace Research6969.EarlyJoinBridgePairRoute

open EarlyJoinBridgeOrdinaryRoute (Region)

abbrev AxisRun (i : Fin 18) (r : Region) (wt : ℕ) (wh : Option ℕ) :=
  Checkpoint.EarlyJoinBridgeStockAxis.Run (fun a => Done i ⟨r,a,some a,wt,wh⟩)

theorem axesOfRun {i : Fin 18} {r : Region} {wt : ℕ} {wh : Option ℕ}
    (lo n : ℕ) (run : AxisRun i r wt wh lo (n+1)) :
    Done i ⟨r,lo,some (lo+n),wt,wh⟩ := by
  intro s h
  let a := Research6966.PadeNativeQuotient.axis s.native.poly 1
  have ha : a ≤ lo+n := h.ah _ rfl
  exact Checkpoint.EarlyJoinBridgeStockAxis.atIndex run h.al (show a < lo+(n+1) by omega) s
    ⟨h.root,le_rfl,fun _ eq => (Option.some.inj eq).le,h.wl,h.wh⟩

end Research6969.EarlyJoinBridgePairRoute

namespace Research6969.EarlyJoinBridgeStockPairs

open EarlyJoinBridgePairRoute

theorem fromCheck {i : Fin 18} {row : EarlyJoinBridgePairCell.Row} {decision : EarlyJoinBridgePairPrices.Decision}
    (paid : EarlyJoinBridgePairPrices.valid row i decision) (endWeight : Option ℕ)
    (validEnd : EarlyJoinBridgePairProof.node decision = true → endWeight = some decision.cutoff) :
    Done i (of_row row endWeight) :=
  EarlyJoinBridgePairLeaves.paired row decision paid endWeight validEnd

abbrev surfaceWhole : EarlyJoinBridgePairPrices.Decision := ⟨.surface,.whole,.impossible,0⟩
abbrev markedWhole : EarlyJoinBridgePairPrices.Decision := ⟨.marked,.whole,.impossible,0⟩
abbrev markedAxisWhole : EarlyJoinBridgePairPrices.Decision := ⟨.markedAxis,.whole,.impossible,0⟩
abbrev separateWhole : EarlyJoinBridgePairPrices.Decision := ⟨.separate,.whole,.impossible,0⟩
abbrev surfaceIntersection : EarlyJoinBridgePairPrices.Decision := ⟨.surface,.intersection,.impossible,0⟩
abbrev markedIntersection : EarlyJoinBridgePairPrices.Decision := ⟨.marked,.intersection,.impossible,0⟩
abbrev markedAxisIntersection : EarlyJoinBridgePairPrices.Decision := ⟨.markedAxis,.intersection,.impossible,0⟩
abbrev separateIntersection : EarlyJoinBridgePairPrices.Decision := ⟨.separate,.intersection,.impossible,0⟩

structure Receipt where
  row : EarlyJoinBridgePairCell.Row
  seed : Fin 18
  choice : EarlyJoinBridgePairPrices.Decision

def checked (data : List Receipt) : Bool :=
  data.all fun e => decide (EarlyJoinBridgePairPrices.valid e.row e.seed e.choice)

abbrev ValidAt (data : List Receipt) (i : Fin data.length) : Prop :=
  EarlyJoinBridgePairPrices.valid (data.get i).row (data.get i).seed (data.get i).choice

theorem atChecked {data : List Receipt} (paid : checked data = true) (i : Fin data.length) :
    ValidAt data i := by
  unfold checked at paid
  exact of_decide_eq_true (List.all_eq_true.mp paid _ (List.get_mem data i))

end Research6969.EarlyJoinBridgeStockPairs
namespace Research6969.EarlyJoinBridgeStockPairs

def Receipt.endWeight (r : Receipt) : Option ℕ :=
  if EarlyJoinBridgePairProof.node r.choice then some r.choice.cutoff else none

abbrev Receipt.Done (r : Receipt) : Prop :=
  EarlyJoinBridgePairRoute.Done r.seed (EarlyJoinBridgePairRoute.of_row r.row r.endWeight)

theorem doneAt {rows : List Receipt} (paid : checked rows = true) (i : Fin rows.length) :
    (rows.get i).Done :=
  fromCheck (atChecked paid i) _ (fun yes => if_pos yes)

end Research6969.EarlyJoinBridgeStockPairs

end Merged_CP_EarlyJoinBridgeStockPairs
