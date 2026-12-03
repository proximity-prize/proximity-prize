import ProximityPrize.SubmissionLower.CP_MidJoinStockFast
import ProximityPrize.SubmissionLower.CP_EarlyJoinBridgePair
import ProximityPrize.SubmissionLower.CP_Batch_EarlyJoinHelper_b79d5afc7215f8b7
import ProximityPrize.SubmissionLower.CP_MidJoinStockLedger
set_option Elab.async false

-- merge9 module CP_EarlyJoinBridgePrefix
section Merged_CP_EarlyJoinBridgePrefix

set_option Elab.async false

section Z6969Source0659
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

namespace Lower6960.EarlyJoinBridgePrefix
noncomputable section

open Finset Polynomial
open K1 (K I p)
open K1_14 (Jet atX jetAt)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (Active RowCaps mass)
open K1_14_3 (Surface Parent)
open Mid6971RescueGeometry (Model Family OnSurface)
open EarlyJoinBridgeRescue (graphShape regular)
open Research6969 Research6966
open scoped Classical Differential BigOperators

open EarlyJoinBridgePairExit (compensate)

theorem coefficient_mono : Monotone JointLedger.coefficient := by
  intro j k le
  unfold JointLedger.coefficient
  apply Nat.mul_le_mul_right
  apply Nat.sub_le_sub_right
  exact Nat.add_le_add (Near6969FactorPrice.rate_mono (max_le_max le_rfl le))
    (Nat.mul_le_mul_left _ le)

theorem marked_exit {u del} {M : Model u del} {Γ T : Finset K}
    (F : Family M Γ) (sub : T⊆Γ) (hi : M.overhead.toNat≤2432)
    {S : Finset Surface} (geo : ∀q∈S,Parent q)
    (src : Finset (Ideal Ambient)) (active : ∀J∈src,Active J)
    (origin : ∀q∈S,∃J∈src,q.asIdeal=J.comap toJet)
    (on : ∀γ∈T,∃q∈S,OnSurface F q γ)
    (credit : Fin 4→ℕ) {e v : ℕ} (ec : mass src 0 ≤ e) (vc : mass src 1 ≤ v)
    (small : e<64) (char : (2*e-1)*v<p) :
    T.card ≤ (∑k,credit k*mass src k)+
      (JointLedger.coefficient e-credit 1)*v+2*e^2 := by
  obtain ⟨f,proj⟩ := JointProjection.exists_product S geo
  have measures := JointProjection.measures proj src active origin
  have deg := measures.1.trans ec
  have actual := Checkpoint.EarlyJoinMarked.owned_count_eval F sub hi f proj.primitive proj.separable
    (deg.trans_lt small) measures.2
    ((Nat.mul_le_mul
      (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 deg) 1) vc).trans_lt char) (by
      intro γ mem
      obtain ⟨q,hq,mark⟩ := on γ mem
      simpa [jetAt,Polynomial.eval_map] using mark _ (proj.vanishes hq))
  by_cases z : f.natDegree=0
  · simp only [z, JointMarked.price, if_true] at actual
    exact actual.trans (Nat.zero_le _)
  rw [JointMarked.price, if_neg z] at actual
  have lin : (Near6969FactorPrice.rate (max 3 f.natDegree)+2*f.natDegree-1)*
      (p*mass src 1) ≤ JointLedger.coefficient e * mass src 1 := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul (coefficient_mono deg) le_rfl
  have curve : (max 3 f.natDegree-1)*f.natDegree ≤ 2*e^2 := by
    have ep : 1≤e := (Nat.pos_of_ne_zero z).trans_le deg
    have b : max 3 f.natDegree-1 ≤ 2*e := by
      have h : max 3 f.natDegree ≤ 2*e+1 := max_le (by omega) (by omega)
      omega
    simpa only [pow_two,Nat.mul_assoc] using Nat.mul_le_mul b deg
  have pay := compensate (JointLedger.coefficient e) (credit 1) (mass src 1) v vc
  simp only [Fin.sum_univ_four]
  omega

end
end Lower6960.EarlyJoinBridgePrefix
end Z6969Source0659

section Z6969Source0676
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

namespace Lower6960.EarlyJoinBridgePrefix
noncomputable section

open Finset Polynomial
open K1 (K p)
open K1_14 (Jet Equation jetAt)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (Active RowCaps mass)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_3 (Surface Parent)
open Mid6971RescueGeometry (Model Family OnSurface word)
open EarlyJoinBridgeMain (Pricing Band)
open EarlyJoinBridgePairExit (graph_exit)
open EarlyJoinBridgeRescue (EarlyPrice graphShape)
open Research6969 Research6966
open scoped Classical BigOperators

/-- Terminal input for an early event's own invoice. The main book keeps
the whole projected degree and both available seed-credit columns. -/
structure Packet {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (fee ord seed e v : ℕ) where
  paid : Finset K
  parents : Finset Surface
  projected : Equation
  project : JointProjection.Product parents projected
  geo : ∀ q∈parents,Parent q
  terminal : ∀ q∈parents,TerminalBanks.Pass Crt (word M) 179720 Research6969.SpreadCatalogue.shape q
  degree_cap : projected.natDegree ≤ e
  seed_cap : K1_14_4.seedDegree projected ≤ v
  bill : paid.card+ord*projected.natDegree+seed*K1_14_4.seedDegree projected≤fee
  cover : ∀ z∈Γ,z∈paid ∨ ∃q∈parents,OnSurface F q z

private theorem cap_nat {n k : ℕ} {q : ℚ}
    (cap : (n : ℚ) ≤ q) (rounded : q < (k : ℚ)+1) : n ≤ k := by
  apply Nat.le_of_lt_succ
  exact_mod_cast cap.trans_lt rounded

structure Exit where
  mDegree : ℕ
  mWidth : ℕ
  rDegree : ℕ
  rWidth : ℕ
  marked : Bool

def Exit.extra (x : Exit) (band : Band) (rp : EarlyPrice) : ℕ :=
  let d := 131071+band.last
  if x.marked then
    (JointLedger.coefficient x.rDegree-rp.credit 1)*x.rWidth+2*x.rDegree^2
  else
    (Checkpoint.MidJoinStockWords.Rates.seedWeight d rp.seed^2-rp.credit 0)*x.rDegree+
    (2*Checkpoint.MidJoinStockWords.Rates.seedWeight d rp.seed*Checkpoint.MidJoinStockWords.Rates.ordWeight d (rp.degree-1)-rp.credit 1)*x.rWidth

structure Exit.Valid (x : Exit) (main : EarlyJoinBridgeMain.Plan)
    (rescue : EarlyJoinBridgeRescue.Plan) (rp : EarlyPrice) : Prop where
  mDegree : main.history main.last 0 < (x.mDegree : ℚ)+1
  mWidth : main.history main.last 1 < (x.mWidth : ℚ)+1
  rDegree : rescue.history rp.stop 0 < (x.rDegree : ℚ)+1
  rWidth : rescue.history rp.stop 1 < (x.rWidth : ℚ)+1
  tame : x.marked=true → x.rDegree<64 ∧ (2*x.rDegree-1)*x.rWidth<p

theorem settle {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    {main : EarlyJoinBridgeMain.Plan} {mp : Pricing} {band : Band}
    (mainValid : main.Valid) (mainPrice : mp.Valid main band)
    {first extra a low floor : ℕ} {outer : P1_7.Bank}
    (mainSource : main.Sources first band.last outer extra a low floor)
    {rescue : EarlyJoinBridgeRescue.Plan} {rp : EarlyPrice}
    (rescueSource : rescue.Sources first band.last) (rescuePrice : rp.Valid rescue band)
    (x : Exit) (checks : x.Valid main rescue rp) (firstPositive : 0<first) (bandFit : band.last≤2432)
    (lo : first ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ band.last)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G) (prime : Prime G)
    (slope : G.natDegree = 1) (seeded : UsesSeed G) (caps : RowCaps G rescue.primeShape)
    (known : PrefixRows.Common (evaluated Crt (word M) outer.shape
      (HelperSource.cutoffCount outer.shape 179720 M.overhead.toNat 10-1)) G)
    (nonlinear : 2 ≤ jetDegree G)
    (mainDegree : a ≤ jetDegree G) (mainSeed : low ≤ seedDegree G)
    (mainFloor : floor ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw)
    (rescueDegree : rescue.degree ≤ jetDegree G) (rescueSeed : rescue.seedFloor ≤ seedDegree G)
    (rescueFloor : rescue.physicalFloor ≤ RawPhysicalDegree.weight (131071-M.overhead.toNat)
      (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (Packet F Crt (mp.fee+rp.fee+x.extra band rp) (mp.retainedCredit 0)
      (mp.retainedCredit 1+mp.retainedCredit 2) x.mDegree x.mWidth) := by
  obtain ⟨R,J,Q,B,paid,A,S,_,pay,ms,rs,mg,mo,rg,covered⟩ :=
    EarlyJoinBridgePair.produce F Crt mainValid mainPrice mainSource rescueSource rescuePrice firstPositive
      lo hi noPole residues phys prime slope seeded caps known mainDegree mainSeed mainFloor
      rescueDegree rescueSeed rescueFloor
  have ma (P) (mem : P∈J.final) : Active P := (J.kept_geom (mem_filter.mp mem).1).1
  have ra (P) (mem : P∈B.final) : Active P :=
    (Q.parent_geom (EarlyJoinBridgeRescue.Invoice.Book.final_initial B mem)).1
  let T := Γ.filter (fun γ => jetAt G (M.label γ) (F.scalar γ)=0 ∧
    EarlyJoinBridgeRescue.regular G (M.label γ) (F.scalar γ) ∧ ∃q∈S,OnSurface F q γ)
  have tr : T⊆Γ := filter_subset _ _
  have rgeo : ∀ q∈S,Parent q := fun q h => (rg q h).1
  have rorigin : ∀ q∈S,∃P∈B.final,q.asIdeal=P.comap toJet := fun q h => (rg q h).2.2
  have ton : ∀γ∈T,∃q∈S,OnSurface F q γ := fun _ h => (mem_filter.mp h).2.2.2
  have rd := cap_nat (rs 0) checks.rDegree
  have rw := cap_nat (rs 1) checks.rWidth
  have hiAll : M.overhead.toNat≤2432 := hi.trans bandFit
  have exit : T.card ≤ EarlyJoinBridgeRescue.Invoice.charge B rp.credit+x.extra band rp := by
    cases hm : x.marked
    · have cc : RowCaps G (graphShape rp.degree rp.seed) := rescuePrice.graph_shape ▸ caps
      have ph : 131071+M.overhead≤((131071+band.last:ℕ):ℤ) := by
        push_cast
        omega
      simpa only [Exit.extra,hm,Bool.false_eq_true,ite_false,EarlyJoinBridgeRescue.Invoice.charge,add_assoc] using
        graph_exit F tr prime slope nonlinear rescuePrice.seed_pos cc ph
          (by cases band <;> decide) (by cases band <;> decide) (by cases band <;> decide)
          rgeo B.final ra rorigin ton
          (fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.2.1) rp.credit rd rw
    · obtain ⟨small,char⟩ := checks.tame hm
      simpa only [Exit.extra,hm,ite_true,EarlyJoinBridgeRescue.Invoice.charge,add_assoc] using
        marked_exit F tr hiAll rgeo B.final ra rorigin ton rp.credit rd rw small char
  obtain ⟨f,project⟩ := JointProjection.exists_product A (fun q h => (mg q h).1)
  have measures := JointProjection.measures project J.final ma mo
  have credit := JointProjection.credit project J.final ma mo mp.retainedCredit
    (e:=f.natDegree) (v:=K1_14_4.seedDegree f) le_rfl le_rfl
  change _ ≤ mp.charge J.final at credit
  refine ⟨⟨paid∪T,A,f,project,fun q h=>(mg q h).1,fun q h=>(mg q h).2,
    measures.1.trans (cap_nat (ms 0) checks.mDegree),
    measures.2.trans (cap_nat (ms 1) checks.mWidth),?_,?_⟩⟩
  · have union := card_union_le paid T
    omega
  · intro γ mem
    rcases covered γ mem with taken|⟨_,q,hq,on⟩|resc
    · exact Or.inl (mem_union_left _ taken)
    · exact Or.inr ⟨q,hq,on⟩
    · exact Or.inl (mem_union_right _ (mem_filter.mpr ⟨mem,resc⟩))

end
end Lower6960.EarlyJoinBridgePrefix
end Z6969Source0676

section Z6969Source0687
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 18000

namespace Lower6960.EarlyJoinBridgePrefix
noncomputable section

open Finset Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift evaluated MarkResidues nodeL)
open K1_14_2_2 (RowCaps)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open EarlyJoinBridgeMain (Band)
open EarlyJoinBridgeRescue (graphShape)
open Mid6971RescueGeometry (Model Family word)
open Research6966

structure NearCase (a l u w : ℕ) where
  main : EarlyJoinBridgeMain.Plan
  mp : EarlyJoinBridgeMain.Pricing
  valid : main.Valid
  mainPrice : mp.Valid main Band.near
  mainSource : main.Sources 2412 2432 EarlyJoinBridgeHelper.helperBank 128638 a l w
  rescue : EarlyJoinBridgeRescue.Plan
  rp : EarlyJoinBridgeRescue.EarlyPrice
  rescueSource : rescue.Sources 2412 2432
  rescuePrice : rp.Valid rescue Band.near
  rdegree : rescue.degree=a
  rshape : rescue.primeShape=graphShape a u
  rseed : rescue.seedFloor=l
  rfloor : rescue.physicalFloor=w
  exit : Exit
  checks : exit.Valid main rescue rp

def NearCase.fee {a l u w} (c : NearCase a l u w) : ℕ :=
  c.mp.fee+c.rp.fee+c.exit.extra Band.near c.rp

theorem NearCase.run {a l u w : ℕ} (c : NearCase a l u w)
    {u₀ del} {M : Model u₀ del} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2412 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2432)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} (phys : HelperPhysicalModel.Model Crt G)
    (known : PrefixRows.Common (evaluated Crt (word M) EarlyJoinBridgeHelper.helperBank.shape
      (EarlyJoinBridgeHelper.helperCutoff M.overhead.toNat)) G)
    (slope : G.natDegree=1) (degree : jetDegree G=a) (nonlinear : 2≤a)
    (seed : l≤seedDegree G) (upper : seedDegree G≤u)
    (floor : w≤RawPhysicalDegree.weight (131071-M.overhead.toNat) (131071-M.overhead.toNat-1) phys.raw) :
    Nonempty (Packet F Crt c.fee (c.mp.retainedCredit 0) (c.mp.retainedCredit 1+c.mp.retainedCredit 2)
      c.exit.mDegree c.exit.mWidth) := by
  have caps : RowCaps G c.rescue.primeShape := by
    rw [c.rshape]
    intro j i hn
    have h : G.coeff j ≠ 0 := fun eq => hn (by simp [eq])
    exact ⟨(K1_14_2_2_2_1.jetDegree_le G a).mp degree.le j i hn,
      (le_natDegree_of_ne_zero h).trans slope.le,
      (K1_14_2_2_2_1.seedDegree_le G u).mp upper j i⟩
  exact settle F Crt c.valid c.mainPrice c.mainSource c.rescueSource c.rescuePrice
    c.exit c.checks (by decide) (by decide) lo hi noPole residues phys
    (Stock6971Transfer.prime_of_irred known.1) slope known.2.2.1 caps known
    (degree.symm ▸ nonlinear) degree.ge seed floor
    (c.rdegree.symm ▸ degree.ge) (c.rseed.symm ▸ seed) (c.rfloor.symm ▸ floor)

end
end Lower6960.EarlyJoinBridgePrefix
end Z6969Source0687

section Z6969Source0767
set_option autoImplicit true
namespace Lower6960.EarlyJoinBridgePrefix
noncomputable section

open K1_14_1 (PoleData CRTLift)
open Mid6971RescueGeometry (Model Family)

abbrev nearFee : ℕ := 234329630343844473
abbrev nearOrd : ℕ := 133994566145700
abbrev nearSeed : ℕ := 1590006772040
abbrev nearGrade : ℕ := 351
abbrev nearWidth : ℕ := 6143

theorem Packet.reprice {u del} {M : Model u del} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D}
    {fee ord seed e v fee' ord' seed' e' v' : ℕ}
    (P : Packet F Crt fee ord seed e v) (eg : e≤e') (vg : v≤v')
    (budget : fee+(ord'-ord)*e+(seed'-seed)*v≤fee') :
    Nonempty (Packet F Crt fee' ord' seed' e' v') := by
  have ordPrice := EarlyJoinBridgePairExit.compensate ord' ord P.projected.natDegree e P.degree_cap
  have seedPrice := EarlyJoinBridgePairExit.compensate seed' seed (K1_14_4.seedDegree P.projected) v P.seed_cap
  have paid := P.bill
  exact ⟨⟨P.paid,P.parents,P.projected,P.project,P.geo,P.terminal,
    P.degree_cap.trans eg,P.seed_cap.trans vg,by omega,P.cover⟩⟩

def NearCase.uniform {a l u w : ℕ} (c : NearCase a l u w) : Prop :=
  c.exit.mDegree≤nearGrade ∧ c.exit.mWidth≤nearWidth ∧
    c.fee+(nearOrd-c.mp.retainedCredit 0)*c.exit.mDegree+
      (nearSeed-(c.mp.retainedCredit 1+c.mp.retainedCredit 2))*c.exit.mWidth≤nearFee

def UniformAllowed (a u : ℕ) : Prop :=
  (a=2 → 20≤u) ∧ (a=3 → u≤40) ∧ (a=5 → u≤25 ∨ 41≤u)

instance (a u : ℕ) : Decidable (UniformAllowed a u) := by
  unfold UniformAllowed
  infer_instance

end
end Lower6960.EarlyJoinBridgePrefix
end Z6969Source0767

end Merged_CP_EarlyJoinBridgePrefix

-- merge9 module CP_EarlyJoinBridgeSmall
section Merged_CP_EarlyJoinBridgeSmall

set_option Elab.async false

section Z6969Source0551
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeSmallInvoice
noncomputable section
open K1 (K I p)
open K1_14 (FX Seeds Jet Equation graphEval jetAt atX)
open K1_14_3 (Surface ProjectedProduct SeedField)
open Research6966
open Research6966.PadeNativeQuotient (Native)
open Research6966.NativeGraphExceptional (den rhs)
open Research6966.NonlinearMarkRows (evaluate)
open NativeSurfaceCount (label regular_equation round_price)
open Finset Polynomial
open scoped Classical Differential
set_option maxRecDepth 7000
set_option maxHeartbeats 1100000

open Checkpoint.MidJoinStockWords.Rates (seedWeight ordWeight)

/-- At a regular rescue mark the exclusive polynomial and the graph law
hold on the same word. Either counting theorem applies to this same set. -/
theorem invoice_optional {u del} {M:P1.ModelAt 33775 u del} {Γ S:Finset K}
    (F:P1.FamilyAt 179720 M Γ) (sub:S⊆Γ) (hi:M.overhead.toNat≤2432)
    {A B:Finset Surface} {f g h:Equation} (main:JointProjection.Product A f)
    (rescue:JointProjection.Product B g) (union:JointProjection.Product (A∪B) h)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (nonlinear:2≤G.graphDegree)
    {degree U:ℕ} (pos:0<U) (dp:0<degree) (phys:131071+M.overhead≤(degree:ℤ))
    (gap:degree<179720) (tame:degree<p)
    (width:∀ j i,((N.poly.coeff j).coeff i).totalDegree≤U)
    (grade:h.natDegree<64)
    (smallF:(2*h.natDegree-1)*K1_14_4.seedDegree f<p)
    (smallG:(2*h.natDegree-1)*K1_14_4.seedDegree g<p)
    (owners:∀z∈S,∃Q∈A∪B,∀P∈Q.asIdeal,jetAt P (M.label z) (F.scalar z)=0)
    (law:∀ z∈S,jetAt (C f) (M.label z) (F.scalar z)≠0 →
      evaluate (label (M.label z)) (atX (F.scalar z)) (den N)*atX (F.scalar z).derivative=
      evaluate (label (M.label z)) (atX (F.scalar z)) (rhs N))
    (regular:∀ z∈S,jetAt (C f) (M.label z) (F.scalar z)≠0 →
      evaluate (label (M.label z)) (atX (F.scalar z)) (den N)≠0) :
    ∃ j w:ℕ,f.natDegree+j=h.natDegree ∧ j≤g.natDegree ∧ w≤K1_14_4.seedDegree g ∧
      S.card≤JointMarked.price f.natDegree (K1_14_4.seedDegree f)+
        min (JointMarked.price j w) (j*seedWeight degree U^2+
          2*w*seedWeight degree U*ordWeight degree (G.graphDegree-1)) := by
  classical
  obtain ⟨e,eq,dvd,enz,sum,sep⟩:=JointProjection.exclusive main rescue union
  obtain ⟨prim,seed⟩:=JointProjection.remainder rescue dvd
  let ev (z:K):Equation→+*FX:=eval₂RingHom (graphEval (M.label z)) (atX (F.scalar z))
  let P:=S.filter fun z=>ev z f=0
  let E:=S\P
  have psub:P⊆S:=filter_subset _ _
  have esub:E⊆S:=sdiff_subset
  have actual (z) (hz:z∈S):ev z h=0:=by
    obtain ⟨Q,hQ,hit⟩:=owners z hz
    simpa [ev,jetAt] using hit (C h) (union.vanishes hQ)
  have read (z) (q:Equation):ev z q=(q.map (graphEval (M.label z))).eval (atX (F.scalar z)):=by
    simp [ev,Polynomial.eval_map]
  have absent z (hz:z∈E):ev z f≠0:=fun zero=>(mem_sdiff.mp hz).2 (mem_filter.mpr ⟨esub hz,zero⟩)
  have outside z (hz:z∈E):jetAt (C f) (M.label z) (F.scalar z)≠0:=by simpa [jetAt,ev] using absent z hz
  have cell z (hz:z∈E):ev z e=0:=by
    have atZ:=actual z (esub hz)
    rw [eq,map_mul] at atZ
    exact (mul_eq_zero.mp atZ).resolve_left (absent z hz)
  have lp:f.natDegree≤h.natDegree:=by omega
  have le':e.natDegree≤h.natDegree:=by omega
  have priceP:=Checkpoint.EarlyJoinMarked.owned_count_eval F (psub.trans sub) (hi.trans (by decide)) f main.primitive main.separable (lp.trans_lt grade) le_rfl
    ((Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 lp) 1)).trans_lt smallF) (by
      intro z hz;rw [←read];exact (mem_filter.mp hz).2)
  have priceE:=Checkpoint.EarlyJoinMarked.owned_count_eval F (esub.trans sub) (hi.trans (by decide)) e prim sep (le'.trans_lt grade) le_rfl
    ((Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 le') 1) seed).trans_lt smallG)
    (fun z hz=>(read z e).symm.trans (cell z hz))
  have fit:179720≤Fintype.card I:=by rw [show Fintype.card I=262144 from Fintype.card_fin (2^18)]; decide
  have charged:=regular_equation F (esub.trans sub) enz N gp nonlinear pos width
    ((K1_14_4.seedDegree_le_iff ..).mp le_rfl) phys dp gap fit tame
    (fun z hz=>law z (esub hz) (outside z hz)) (fun z hz=>cell z hz)
    (fun z hz=>regular z (esub hz) (outside z hz))
  have q:=round_price (bad:=0) (g:=e.natDegree) (v:=K1_14_4.seedDegree e) (r:=G.graphDegree-1) (u:=U)
    (n:=Fintype.card I) (a:=179720) (d:=degree) (by simpa using charged)
  simp only [Nat.zero_add] at q
  have priceBoth:=le_min priceE q
  refine ⟨_,_,sum,natDegree_le_of_dvd dvd rescue.primitive.ne_zero,seed,?_⟩
  have part:E.card+P.card=S.card:=card_sdiff_add_card_eq_card psub
  rw [←part,Nat.add_comm E.card]
  exact Nat.add_le_add priceP priceBoth

end
end Research6969.EarlyJoinBridgeSmallInvoice
end Z6969Source0551

section Z6969Source0658
set_option autoImplicit true
namespace Research6969.EarlyJoinBridgeSmall
noncomputable section
open Finset Polynomial
open K1 (K p)
open K1_14 (Equation FX Jet Seeds graphEval atX jetAt)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (Active mass)
open K1_14_3 (Surface Parent SeedField)
open Research6966
open PadeNativeQuotient (Native)
open NativeGraphExceptional (den rhs)
open NonlinearMarkRows (evaluate)
open NativeSurfaceCount (label)
open JointLedger (Book Pass)
open Checkpoint.MidJoinStockWords.Rates (seedWeight ordWeight)
open scoped Classical Differential
set_option maxRecDepth 9000
set_option maxHeartbeats 1600000

theorem bounded {u del} {M:P1.ModelAt 33775 u del} {Γ:Finset K} (F:P1.FamilyAt 179720 M Γ)
    (hi:M.overhead.toNat≤2432) (paid:Finset K) (A B:Finset Surface) (mainGeo:∀q∈A,Parent q) (rescueGeo:∀q∈B,Parent q)
    (mainSources rescueSources:Finset (Ideal Ambient)) (ma:∀Q∈mainSources,Active Q) (ra:∀Q∈rescueSources,Active Q)
    (mo:∀q∈A,∃Q∈mainSources,q.asIdeal=Q.comap toJet) (ro:∀q∈B,∃Q∈rescueSources,q.asIdeal=Q.comap toJet)
    (m r:Book) (wm wr:Fin 4→ℕ) (m0:m.ordinateCredit=wm 0) (m12:m.seedCredit=wm 1+wm 2)
    (r0:r.ordinateCredit=wr 0) (r12:r.seedCredit=wr 1+wr 2)
    (paidCap:paid.card+(∑k,wm k*mass mainSources k)+(∑k,wr k*mass rescueSources k)≤m.fee+r.fee)
    (sizeM:mass mainSources 1≤m.seedMass) (sizeR:mass rescueSources 1≤r.seedMass)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (nonlinear:2≤G.graphDegree)
    {degree U limit:ℕ} (pos:0<U) (dp:0<degree) (phys:131071+M.overhead≤(degree:ℤ))
    (gap:degree<179720) (tame:degree<p) (width:∀ j i,((N.poly.coeff j).coeff i).totalDegree≤U)
    (cover:∀ z∈Γ,z∈paid ∨ (∃q∈A,∀P∈q.asIdeal,jetAt P (M.label z) (F.scalar z)=0) ∨
      ((evaluate (label (M.label z)) (atX (F.scalar z)) (den N)*atX (F.scalar z).derivative=
        evaluate (label (M.label z)) (atX (F.scalar z)) (rhs N)) ∧
       evaluate (label (M.label z)) (atX (F.scalar z)) (den N)≠0 ∧
       ∃q∈B,∀P∈q.asIdeal,jetAt P (M.label z) (F.scalar z)=0))
    {maxDegree:ℕ} (allowed:maxDegree<64) {h:Equation} (union:JointProjection.Product (A∪B) h) (grade:h.natDegree≤maxDegree)
    (guardM:(2*maxDegree-1)*m.seedMass<p) (guardR:(2*maxDegree-1)*r.seedMass<p)
    (table:∀ i j:Fin (maxDegree+1),i.val+j.val≤maxDegree→Pass m r (seedWeight degree U)
      (ordWeight degree (G.graphDegree-1)) limit i.val j.val) : Γ.card≤limit := by
  classical
  obtain ⟨f,main⟩:=JointProjection.exists_product A mainGeo
  obtain ⟨g,rescue⟩:=JointProjection.exists_product B rescueGeo
  let S:=Γ\paid
  have sub:S⊆Γ:=sdiff_subset
  have mainSeed:=((JointProjection.measures main mainSources ma mo).2).trans sizeM
  have rescueSeed:=((JointProjection.measures rescue rescueSources ra ro).2).trans sizeR
  have details z (hz:z∈S) (miss:jetAt (C f) (M.label z) (F.scalar z)≠0) :
      (evaluate (label (M.label z)) (atX (F.scalar z)) (den N)*atX (F.scalar z).derivative=
        evaluate (label (M.label z)) (atX (F.scalar z)) (rhs N)) ∧
        evaluate (label (M.label z)) (atX (F.scalar z)) (den N)≠0 := by
    rcases (cover z (sub hz)).resolve_left (mem_sdiff.mp hz).2 with ⟨q,hq,mark⟩ | ⟨law,reg,_⟩
    · exact (miss (mark _ (main.vanishes hq))).elim
    · exact ⟨law,reg⟩
  have owners z (hz:z∈S) : ∃q∈A∪B,∀P∈q.asIdeal,jetAt P (M.label z) (F.scalar z)=0:=by
    rcases (cover z (sub hz)).resolve_left (mem_sdiff.mp hz).2 with ⟨q,hq,mark⟩|⟨_,_,q,hq,mark⟩
    · exact ⟨q,mem_union_left _ hq,mark⟩
    · exact ⟨q,mem_union_right _ hq,mark⟩
  have coef:2*h.natDegree-1≤2*maxDegree-1:=by omega
  obtain ⟨j,w,sum,jcap,wcap,count⟩:=EarlyJoinBridgeSmallInvoice.invoice_optional F sub hi main rescue union N gp nonlinear pos dp phys
    gap tame width (by omega) ((Nat.mul_le_mul coef mainSeed).trans_lt guardM)
    ((Nat.mul_le_mul coef rescueSeed).trans_lt guardR) owners
    (fun z hz miss=>(details z hz miss).1) (fun z hz miss=>(details z hz miss).2)
  have cm:=JointProjection.credit main mainSources ma mo wm (e:=f.natDegree) (v:=K1_14_4.seedDegree f) le_rfl le_rfl
  have cr:=JointProjection.credit rescue rescueSources ra ro wr jcap wcap
  rw [←m0,←m12] at cm
  rw [←r0,←r12] at cr
  have fair:=table ⟨f.natDegree,by omega⟩ ⟨j,by omega⟩ (by simpa using sum.trans_le grade)
  apply JointLedger.consume m r (i:=f.natDegree) (j:=j) (v:=K1_14_4.seedDegree f) (w:=w) (paid:=paid.card)
    (surviving:=S.card) card_le_card_sdiff_add_card _ count mainSeed (wcap.trans rescueSeed) fair
  omega

theorem small {u del} {M:P1.ModelAt 33775 u del} {Γ:Finset K} (F:P1.FamilyAt 179720 M Γ)
    (hi:M.overhead.toNat≤2432) (paid:Finset K) (A B:Finset Surface) (mainGeo:∀q∈A,Parent q) (rescueGeo:∀q∈B,Parent q)
    (mainSources rescueSources:Finset (Ideal Ambient)) (ma:∀Q∈mainSources,Active Q) (ra:∀Q∈rescueSources,Active Q)
    (mo:∀q∈A,∃Q∈mainSources,q.asIdeal=Q.comap toJet) (ro:∀q∈B,∃Q∈rescueSources,q.asIdeal=Q.comap toJet)
    (m r:Book) (wm wr:Fin 4→ℕ) (m0:m.ordinateCredit=wm 0) (m12:m.seedCredit=wm 1+wm 2)
    (r0:r.ordinateCredit=wr 0) (r12:r.seedCredit=wr 1+wr 2)
    (paidCap:paid.card+(∑k,wm k*mass mainSources k)+(∑k,wr k*mass rescueSources k)≤m.fee+r.fee)
    (sizeM:mass mainSources 1≤m.seedMass) (sizeR:mass rescueSources 1≤r.seedMass)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (nonlinear:2≤G.graphDegree)
    {degree U limit:ℕ} (pos:0<U) (dp:0<degree) (phys:131071+M.overhead≤(degree:ℤ))
    (gap:degree<179720) (tame:degree<p) (width:∀ j i,((N.poly.coeff j).coeff i).totalDegree≤U)
    (cover:∀ z∈Γ,z∈paid ∨ (∃q∈A,∀P∈q.asIdeal,jetAt P (M.label z) (F.scalar z)=0) ∨
      ((evaluate (label (M.label z)) (atX (F.scalar z)) (den N)*atX (F.scalar z).derivative=
        evaluate (label (M.label z)) (atX (F.scalar z)) (rhs N)) ∧
       evaluate (label (M.label z)) (atX (F.scalar z)) (den N)≠0 ∧
       ∃q∈B,∀P∈q.asIdeal,jetAt P (M.label z) (F.scalar z)=0))
    {h:Equation} (union:JointProjection.Product (A∪B) h) (grade:h.natDegree≤21)
    (guardM:41*m.seedMass<p) (guardR:41*r.seedMass<p)
    (table:∀ i j:Fin 22,i.val+j.val≤21→Pass m r (seedWeight degree U)
      (ordWeight degree (G.graphDegree-1)) limit i.val j.val) : Γ.card≤limit :=
  bounded F hi paid A B mainGeo rescueGeo mainSources rescueSources ma ra mo ro m r wm wr m0 m12 r0 r12 paidCap
    sizeM sizeR N gp nonlinear pos dp phys gap tame width cover (maxDegree:=21) (by decide)
    union grade guardM guardR table


end
end Research6969.EarlyJoinBridgeSmall
end Z6969Source0658

end Merged_CP_EarlyJoinBridgeSmall
