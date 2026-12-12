import ProximityPrize.SubmissionLower.Band2351_ZNearTerminalGeometry
import ProximityPrize.SubmissionLower.Band2351_ZPack0589
import ProximityPrize.SubmissionLower.R6966ProofPadeCutoff
import ProximityPrize.SubmissionLower.R6966ProofPadeNativeQuotient
import ProximityPrize.SubmissionLower.Band2351_ZPack0632
import ProximityPrize.SubmissionLower.Band2351_ZNearTerminalFacts


set_option Elab.async false

namespace B2351

set_option Elab.async false

-- Source: Research6969.OrdinaryBounds
section Z6969Source0854
set_option autoImplicit true
namespace Research6969.OrdinaryBounds
open _root_.Research6969
noncomputable section
open _root_.Research6966 B2351.Research6966
open K1_14 (L FX Equation)
open K1_14_1 (PoleData CRTLift)
open K1_14_2_2_2_1 (seedDegree)
open K1_14_3 (Surface Parent SeedField)
open PadeNativeQuotient (Native)
open PhysicalWindow (Request Triangular Cover)
open Finset
set_option maxRecDepth 8500
set_option maxHeartbeats 1300000

structure Source (first last:ℕ) where
  row:Request
  fits:TerminalWitness.Fits row first last SpreadCatalogue.shape
  cover:∃endpoints,Cover (Triangular row) last first endpoints

structure Cap where
  grade:ℕ
  seed:ℕ

def step {first last} (c:Cap) (t:Source first last) (a l wt:ℕ) (high:Option ℕ):Cap:=
  if t.row.jet=a ∧ 0<t.row.seed ∧ t.row.seed≤l ∧ t.row.weight≤wt then
    ⟨min c.grade ((t.row.shape.B+(a-1)*t.row.shape.J)/(t.row.reserve+1)),
     match high with
     | some v=>min c.seed ((t.row.shape.U+t.row.shape.J*v)/(t.row.reserve+1))
     | none=>c.seed⟩
  else c

def run {first last:ℕ} (a l wt:ℕ) (high:Option ℕ):List (Source first last)→Cap→Cap
  | [],c=>c
  | t::ts,c=>run a l wt high ts (step c t a l wt high)

theorem sound {first last:ℕ} (ts:List (Source first last)) {a lo wt h:ℕ} {high:Option ℕ} {D:PoleData h}
    (Crt:CRTLift D) (word:K1.I→L) (hp:0<h) (hl:h≤131070) (earlier:first≤h) (later:h≤last)
    {S:Finset Surface} (geo:∀q∈S,Parent q) (pass:∀q∈S,TerminalBanks.Pass Crt word 179662 SpreadCatalogue.shape q)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (deg:G.graphDegree=a)
    {H:Equation} (on:NativeWitnessBank.witnessed N S H) (low:lo≤seedDegree N.poly)
    (up:∀v,high=some v→seedDegree N.poly≤v)
    (phys:HelperPhysicalModel.Model Crt N.poly) (physical:wt≤RawPhysicalDegree.weight (131071-h) (131071-h-1) phys.raw)
    (c:Cap) (grade:H.natDegree≤c.grade) (seed:K1_14_4.seedDegree H≤c.seed):
    H.natDegree≤(run a lo wt high ts c).grade ∧ K1_14_4.seedDegree H≤(run a lo wt high ts c).seed:=by
  induction ts generalizing c with
  | nil=>exact ⟨grade,seed⟩
  | cons t ts ih=>
    have all (fits:t.row.jet=a ∧ 0<t.row.seed ∧ t.row.seed≤lo ∧ t.row.weight≤wt) (v:ℕ) (cap:seedDegree N.poly≤v):
        H.natDegree≤(t.row.shape.B+(a-1)*t.row.shape.J)/(t.row.reserve+1) ∧
        K1_14_4.seedDegree H≤(t.row.shape.U+t.row.shape.J*v)/(t.row.reserve+1):=by
      obtain ⟨ends,cert⟩:=t.cover
      obtain ⟨same,pos,floor,weight⟩:=fits
      have lower:=floor.trans low
      have use:=NearTerminal.seeded_of_positive (pos.trans_le lower)
      obtain ⟨g,s⟩:=TerminalWitness.triangular t.fits cert earlier later hp hl Crt word N gp phys on
        (deg.trans same.symm) use (weight.trans physical) lower (fun j i=>(K1_14_2_2_2_1.seedDegree_le ..).mp cap j i) geo pass
      rw [deg] at g
      exact ⟨(Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by simpa only [Nat.mul_comm H.natDegree] using g),
        (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (by simpa only [Nat.mul_comm (K1_14_4.seedDegree H)] using s)⟩
    apply ih
    · dsimp only [step];split
      · rename_i h;exact le_min grade (all h _ le_rfl).1
      · exact grade
    · dsimp only [step];split
      · rename_i h
        cases hh:high with
        | none=>exact seed
        | some v=>exact le_min seed (all h v (up v hh)).2
      · exact seed

end
end Research6969.OrdinaryBounds
end Z6969Source0854

-- Source: Research6969.SharedPhysicalModel
section Z6969Source0855
set_option autoImplicit true
namespace Research6969.SharedPhysicalModel
open _root_.Research6969
noncomputable section
open Polynomial
open K1_14 (Jet)
open K1_14_1 (PoleData CRTLift jetConstant)
open K1_14_1_4 (doubleMap evalRaw specialized)
open K1_14_3 (SeedField SeedClosure fibreRow)
open _root_.Research6966 B2351.Research6966
open scoped Polynomial
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

private abbrev extField:=algebraMap SeedField SeedClosure

/-- Use the very same primitive physical polynomial when switching from
a native helper test to a forced-power test after passage to the seed closure. -/
theorem compatible {h} {D:PoleData h} (Crt:CRTLift D) {G:Pade.Row SeedField}
    (gp:G.primitive) (N:PadeNativeQuotient.Native G) (physical:HelperPhysicalModel.Model Crt N.poly) :
    ∃ M:PadeConcentration.Model Crt G,M.raw=physical.raw := by
  obtain ⟨basis⟩:=PadeConcentration.exists_model Crt gp
  have raw:doubleMap extField (doubleMap evalRaw physical.raw)=doubleMap PadeRawField.rawField physical.raw:=by
    ext j i
    simp only [doubleMap,coe_mapRingHom,coeff_map,PadeRawField.rawField,RingHom.comp_apply]
  have scalar (c:SeedField):doubleMap extField (jetConstant c)=jetConstant (extField c):=by
    simp only [jetConstant,doubleMap,coe_mapRingHom,Polynomial.map_C,RingHom.comp_apply]
  have fixed (c:SeedClosure):basis.transform (jetConstant c)=jetConstant c:=basis.transform.commutes c
  refine ⟨⟨physical.raw,physical.primitive,basis.transform,extField physical.c*N.scalar,
    mul_ne_zero ((map_ne_zero extField).mpr physical.unit_c) N.nonzero,?_,basis.onRows,basis.leading⟩,rfl⟩
  rw [←raw,physical.eq,map_mul,scalar,←basis.onRows,N.eq,map_mul,fixed,map_mul jetConstant,mul_assoc]

end
end Research6969.SharedPhysicalModel
end Z6969Source0855

-- Source: Research6969.PowerBox
section Z6969Source0856
set_option autoImplicit true
namespace Research6969.PowerBox
open _root_.Research6969
noncomputable section
open K1_14 (Shape)
open K1_14_4 (gradeWidth)
open _root_.Research6966 B2351.Research6966 Finset
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

def balanced (n:ℕ):ℕ:=n/2*(n-n/2)

private theorem near_half {x y n:ℕ} (order:x≤y) (room:x+y≤n):x*y≤balanced n:=by
  let m:=n/2
  have h:x≤m:=by dsimp [m];omega
  have hm:2*m≤n:=by dsimp [m];omega
  obtain ⟨d,hd⟩:=Nat.exists_eq_add_of_le h
  obtain ⟨c,hc⟩:=Nat.exists_eq_add_of_le hm
  have ht:y≤n-x:=by omega
  apply (Nat.mul_le_mul_left x ht).trans
  change x*(n-x)≤m*(n-m)
  rw [show n-x=c+d+m by omega,show n-m=c+m by omega,hd]
  nlinarith only [Nat.zero_le (d*d),Nat.zero_le (d*c)]

theorem balanced_le {x y n:ℕ} (room:x+y≤n):x*y≤balanced n:=by
  rcases le_total x y with h|h
  · exact near_half h room
  · rw [Nat.mul_comm];apply near_half h;omega

theorem seed_sum (Q:K1_14.Jet):
    K1_14_2_2_2_1.seedDegree Q ≤ PadeNativeQuotient.axis Q 0+PadeNativeQuotient.axis Q 1 := by
  let S:=K1_14_2_2_2_1.seedVariables Q
  change S.totalDegree≤S.degreeOf 0+S.degreeOf 1
  apply Finset.sup_le
  intro d hd
  change d.sum (fun _ n=>n)≤_
  rw [Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_two]
  exact Nat.add_le_add ((MvPolynomial.degreeOf_le_iff.mp le_rfl) _ hd) ((MvPolynomial.degreeOf_le_iff.mp le_rfl) _ hd)

def boundGrade (B J W w:ℕ):ℕ:=min B ((W+J)/w)

theorem grade_le {B J W w smallW largeW j:ℕ} (positive:0<w) (step:w≤smallW)
    (top:W≤largeW) (index:j≤J):gradeWidth smallW B W j≤boundGrade B J largeW w+1-j := by
  let b:=min B ((W+j)/smallW)
  have sw:0<smallW:=positive.trans_le step
  have room:b*smallW≤W+j:=(Nat.le_div_iff_mul_le sw).mp (min_le_right ..)
  have l:b≤boundGrade B J largeW w:=le_min (min_le_left ..) ((Nat.le_div_iff_mul_le positive).mpr
    (((Nat.mul_le_mul_left b step).trans room).trans (Nat.add_le_add top index)))
  change min (B+1) ((W+j)/smallW+1)-j≤_+1-j
  have eq:min (B+1) ((W+j)/smallW+1)=b+1:=by dsimp [b];omega
  rw [eq]
  omega

def residual (step W B J e k t a wt U lower:ℕ):ℕ :=
  if t*a≤B ∧ t≤J ∧ t*wt≤W ∧ t*lower≤2*U then
    SpreadWindow.lex (boundGrade (B-t*a) (J-t) (W-t*wt) step) (J-t) e (k-t) *
       balanced (2*(U+1)-t*lower)
  else 0

theorem residual_le {step W B J e k t a wt U lower s H weight:ℕ} (axis:Fin 2→ℕ)
    (pos:0<s) (w:s≤step) (top:W≤H) (physical:weight≤wt) (seed:lower≤axis 0+axis 1) :
    PadeResidualBank.cost step W B J e k t a wt (fun _=>U) axis ≤
      residual s H B J e k t a weight U lower := by
  unfold PadeResidualBank.cost
  split
  · rename_i allowed
    obtain ⟨ba,jt,ww,axes⟩:=allowed
    have a0:t*axis 0≤U:=axes 0
    have a1:t*axis 1≤U:=axes 1
    have hs:t*lower≤t*axis 0+t*axis 1:=by simpa only [Nat.mul_add] using Nat.mul_le_mul_left t seed
    have fit:t*lower≤2*U:=by omega
    have phys:(t*weight)≤W:=(Nat.mul_le_mul_left t physical).trans ww
    rw [residual,ite_eq_left ⟨ba,jt,phys.trans top,fit⟩]
    let b:=boundGrade (B-t*a) (J-t) (H-t*weight) s
    rw [←sum_mul]
    apply Nat.mul_le_mul _ _
    · refine (sum_le_sum (fun j hj=>Nat.sub_le_sub_right (grade_le pos w
        ((Nat.sub_le_sub_right top _).trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ physical) H))
        (Nat.lt_succ_iff.mp (mem_range.mp hj))) _)).trans ?_
      exact SpreadWindow.lex_ge b (J-t) e (k-t)
    · change (U-t*axis 0+1)*(U-t*axis 1+1)≤_
      apply balanced_le
      omega
  · exact Nat.zero_le _

end
end Research6969.PowerBox
end Z6969Source0856





-- Source: Research6969.WholeAffine
section Z6969Source0861
set_option autoImplicit true
namespace Research6969.WholeAffine
open _root_.Research6969
noncomputable section
open Finset Polynomial
open K1 (K p)
open K1_14 (Equation Jet)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (Ambient)
open K1_14_2_2 (Active mass)
open K1_14_3 (Surface Parent SeedField ProjectedProduct)
open Lower6960.Far6969RescueGeometry (Model Family OnSurface)
open _root_.Research6966 B2351.Research6966
open PadeNativeQuotient (Native)
open NearBook (owning outside)
open JointLedger (Book markedDebit)
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

def fee (d w:ℕ):ℕ:=p*w+(3*(d*w)^2*(262144-d)^3)/(179662-d)^3

private theorem debit_mono (b:Book):Monotone (markedDebit b):=by
  intro i j le
  by_cases zero:i=0
  · simp [zero,markedDebit]
  · have jn:j≠0:=by omega
    simp only [markedDebit,ite_eq_right zero,ite_eq_right jn]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (GraphLedger.coefficient_mono le) _))
      (Nat.mul_le_mul (Nat.sub_le_sub_right (max_le_max_left 3 le) _) le)

private theorem off_bound {u del} {M:Model u del} {Γ S:Finset K} (F:Family M Γ) (sub:S⊆Γ)
    (hi:M.overhead.toNat≤2733) (b:Book) (weights:Fin 4→ℕ) (wc:b.seedCredit=weights 1+weights 2)
    (parents:Finset Surface) {f:Equation} (project:JointProjection.Product parents f) {off:ℕ}
    (degree:f.natDegree≤off) (small:off<64) (safe:(2*off-1)*b.seedMass<p)
    (sources:Finset (Ideal Ambient)) (active:∀J∈sources,Active J)
    (origins:∀q∈parents,∃J∈sources,q.asIdeal=J.comap K1_14_2.toJet) (cap:mass sources 1≤b.seedMass)
    (marks:∀z∈S,∃q∈parents,OnSurface F q z) :
    S.card≤(∑k,weights k*mass sources k)+markedDebit b off := by
  let v:=K1_14_4.seedDegree f
  have fit:=((JointProjection.measures project sources active origins).2).trans cap
  have price:=JointMarked.owned_count F sub hi f project.primitive project.separable (degree.trans_lt small)
    (le_rfl:K1_14_4.seedDegree f≤v) ((Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 degree) _) fit).trans_lt safe)
    (by intro z hz;obtain ⟨q,hq,on⟩:=marks z hz
        have h:=on (C f) (project.vanishes hq)
        simpa [K1_14.jetAt,Polynomial.eval_map] using h)
  have credit:=JointProjection.credit project sources active origins weights (Nat.zero_le _) (le_rfl : v≤_)
  simp only [Nat.mul_zero,Nat.zero_add,←wc] at credit
  exact price.trans ((JointLedger.marked_le b f.natDegree v fit).trans (Nat.add_le_add credit (debit_mono b degree)))

end
end Research6969.WholeAffine
end Z6969Source0861




-- Source: Research6969.FastCell
section Z6969Source0865
set_option autoImplicit true
namespace Research6969.FastCell
open _root_.Research6969
open JointRouted (seedWeight ordWeight)
open K1 (I)
set_option maxHeartbeats 800000

def ceilRatio (n d:ℕ):ℕ:=(-((-(n:ℤ))/(d:ℤ))).toNat
theorem ratio (n d:ℕ) : ceilRatio n d=⌈(n:ℚ)/d⌉₊:=by
  rw [←Int.ceil_toNat,Rat.ceil_natCast_div_natCast]
  rfl

end Research6969.FastCell
end Z6969Source0865

end B2351
