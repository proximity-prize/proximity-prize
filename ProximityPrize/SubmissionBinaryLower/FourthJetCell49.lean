import ProximityPrize.SubmissionBinaryLower.FourthJetRule49
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveLoss47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthPencilData47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
noncomputable section
variable {D:KerD45Data}
set_option maxRecDepth 18000

open Jet49

theorem Uniform47.window49 {i:I} {u:K[X]} (e:Uniform47 i u) (ct:ChartNative47 D) (k:D.k i≤3):
    ∃n,Jet49.At (shiftBi (x i) (y D i) (F47 D u)) (shiftBi (x i) (y D i) (H47 D u)) (D.k i) n:=by
  obtain ⟨nf,nh⟩:=e.near D (y D i)
  by_cases lo:D.k i≤1
  · obtain ⟨n,shape,fo,ho,exactm⟩:=ct.low i lo
    exact ⟨n,(nf.ord (m:=n) (by omega)).mpr fo,(nh.ord (m:=n) (by omega)).mpr ho,
      exactm.imp (fun t o=>t ((nf.ord (by omega)).mp o)) (fun t o=>t ((nh.ord (by omega)).mp o)),
      shape,by omega⟩
  by_cases k2:D.k i=2
  · obtain ⟨_,fo,ho,_,ex⟩:=ct.two i k2
    rw [k2]
    exact at_two ((nf.ord (by decide:3≤8)).mpr fo) ((nh.ord (by decide:3≤8)).mpr ho)
      (ex.imp (fun t o=>t ((nf.ord (by decide)).mp o)) (fun t o=>t ((nh.ord (by decide)).mp o)))
  have k3:D.k i=3:=by omega
  obtain ⟨ho,he,ko⟩:=ct.three i k3
  rw [k3]
  exact ⟨5,at_three ((nh.ord (by decide:5≤8)).mpr ho) (fun v=>he ((nh.ord (by decide)).mp v))
    (((nf.corr nh).ord (by decide:7≤8)).mpr ko)⟩

theorem Uniform47.basic49 {i:I} {u:K[X]} (e:Uniform47 i u) (ct:ChartNative47 D)
    (k:D.k i≤3) (B:ℕ) :
    ∃d c,ScaledCell47 D i u B d c ∧
      d.cost+bump (rootMultiplicity (x i) (resultant47 D)) (D.k i)+3104700318*zero D i+1414000000*one D i ≤
      9425^2*rootMultiplicity (x i) (resultant47 D)+3997485086+3426426789*three D i+200000*c+200000000*middleSite6451 D i:=by
  by_cases big:45+31*(if D.k i≤1 then 1 else 0)≤ rootMultiplicity (x i) (resultant47 D)
  · obtain ⟨fc,hc⟩:=e.upper D
    obtain ⟨rn,rr⟩:=e.res ct
    have p:=e.parity D (y D i)
    have prim:=ct.prim (x i)
    rw [←(e.near D 0).1.res,←(e.near D 0).2.res] at prim
    have h:Shift (F47 D u) (H47 D u) (x i) (y D i):=⟨fc,hc,rn,prim,p.hodd,p.fe⟩
    obtain ⟨n,a⟩:=e.window49 ct k
    obtain ⟨d,c,m,w⟩:=h.strong B _ _ a k (by rw [rr];exact big) (e.force ct)
    rw [rr] at c
    have pay:d.cost+bump (rootMultiplicity (x i) (resultant47 D)) (D.k i)+3104700318*zero D i+
      1414000000*one D i≤9425^2*rootMultiplicity (x i) (resultant47 D)+3997485086+3426426789*three D i+200000*0:=by
      rw [mul_zero,add_zero]
      simp only [zero,one,three,flag]
      split_ifs at c ⊢ <;> exact c
    refine ⟨d,0,⟨?_,fun v=>m (Finset.mem_filter.mp v).2,?_⟩,pay.trans (Nat.le_add_right _ _)⟩
    · exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_right _ _) _) _) (pay.trans (Nat.le_add_right _ _))
    intro P pn eq b
    simp only [tipReward51,Bool.false_eq_true,ite_false,add_zero]
    have v:=w P pn eq b
    simp only [zero,one,three,hit,flag]
    split_ifs at v ⊢ <;> exact v
  obtain ⟨d,c,r⟩:=e.build ct k B
  refine ⟨d,c,r,?_⟩
  rw [bump,Nat.sub_eq_zero_of_le (le_of_not_ge big),mul_zero,add_zero]
  exact r.spend

theorem Uniform47.gain49 {i:I} {u:K[X]} (e:Uniform47 i u) (ct:ChartNative47 D)
    (k:D.k i≤3) (B:ℕ) (boost:Bool) :
    ∃d c,ScaledCell47 D i u B d c boost ∧
      d.cost+bump (rootMultiplicity (x i) (resultant47 D)) (D.k i)+3104700318*zero D i+1414000000*one D i ≤
      9425^2*rootMultiplicity (x i) (resultant47 D)+3997485086+3426426789*three D i+200000*c+200000000*middleSite6451 D i+tipCost51 boost (D.k i) ((D.gj 1).eval (BinaryIRSProfile.domain i)=0):=by
  cases boost
  · exact e.basic49 ct k B
  by_cases ko:D.k i=1
  · by_cases big:76≤rootMultiplicity (x i) (resultant47 D)
    · obtain ⟨fc,hc⟩:=e.upper D
      obtain ⟨rn,rr⟩:=e.res ct
      have p:=e.parity D (y D i)
      have prim:=ct.prim (x i)
      rw [←(e.near D 0).1.res,←(e.near D 0).2.res] at prim
      have h:Shift (F47 D u) (H47 D u) (x i) (y D i):=⟨fc,hc,rn,prim,p.hodd,p.fe⟩
      obtain ⟨n,a⟩:=e.window49 ct k
      rw [ko] at a
      obtain ⟨d,c,w⟩:=h.strong51 B n a (by rw [rr];exact big)
      rw [rr] at c
      have pay:d.cost+bump (rootMultiplicity (x i) (resultant47 D)) (D.k i)+3104700318*zero D i+
          1414000000*one D i≤9425^2*rootMultiplicity (x i) (resultant47 D)+3997485086+3426426789*three D i+
          200000*0+200000000*middleSite6451 D i+tipCost51 true (D.k i) ((D.gj 1).eval (BinaryIRSProfile.domain i)=0):=by
        clear * - c ko
        simp [zero,one,three,tipCost51,middleSite6451,flag,ko] at c ⊢
        split_ifs <;> omega
      refine ⟨d,0,⟨?_,?_,?_⟩,pay⟩
      · exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_right _ _) _) _) pay
      · intro v;have :=(Finset.mem_filter.mp v).2;omega
      intro P pn eq b
      have v:=w P pn eq b
      simp [zero,one,three,hit,tipReward51,flag,ko]
      split_ifs at v ⊢ <;> omega
    obtain ⟨d,c,r⟩:=e.cell0 ct k B ko.le true
    refine ⟨d,c,r,?_⟩
    rw [bump,Nat.sub_eq_zero_of_le (by rw [ko];exact le_of_not_ge big),mul_zero,add_zero]
    exact r.spend
  obtain ⟨d,c,r,sp⟩:=e.basic49 ct k B
  have cost:tipCost51 true (D.k i) ((D.gj 1).eval (BinaryIRSProfile.domain i)=0)=0:=by simp [tipCost51,flag,ko]
  refine ⟨d,c,⟨by rw [cost,add_zero];exact r.spend,r.mark,?_⟩,by rw [cost,add_zero];exact sp⟩
  intro P pn eq b
  simpa only [tipReward51,one,flag,ko,ite_false,ite_true,Bool.false_eq_true,zero_mul,mul_zero,add_zero] using r.earn P pn eq b

theorem projective_cell49 {D:KerD45Data} (ct:ChartNative47 D) (i:I) (cap:D.k i≤3)
    (V:Finset K) (P Q:K→ K[X])
    (qn:∀y∈V,(Q y).eval (BinaryIRSProfile.domain i)≠0)
    (g:∀y∈V,liftC D (P y) (Q y)=0 ∧ liftH D (P y) (Q y)≠0) (boost:Bool) :
    ∃(d:Deck L) (c:ℕ) (u:L[X]) (z:K → Polynomial L), u.eval (x i)=1 ∧
    d.cost+bump (rootMultiplicity (x i) (resultant47 D)) (D.k i)+3104700318*zero D i+1414000000*one D i ≤
      9425^2*rootMultiplicity (x i) (resultant47 D)+3997485086+3426426789*three D i+200000*c+200000000*middleSite6451 D i+tipCost51 boost (D.k i) ((D.gj 1).eval (BinaryIRSProfile.domain i)=0) ∧
    (i∈regular D → [y D i]∈d.keys ∧ d.wt [y D i]=70531) ∧
    ∀j∈V, z j * (Q j).map ι=u*(P j).map ι ∧
      (let m:=rootMultiplicity (x i) ((liftH D (P j) (Q j)).map ι)
       9425*m+42256*hit D (z j) i+10619*three D i+c+tipReward51 boost (one D i) (hit D (z j) i) ≤ d.reward (taylor (x i) (z j)) ∧
       d.count (taylor (x i) (z j))+2*hit D (z j) i ≤ m+4*(zero D i+one D i)) := by
  obtain ⟨u,e,m⟩:=uniform47 i V Q qn
  choose! b hb using fun j h=>show ∃b,u=Q j*b from m j h
  let w (j:K):=rootMultiplicity (x i) ((liftH D (P j) (Q j)).map ι)
  obtain ⟨d,c,r,cost⟩:=e.gain49 ct cap (V.sup w) boost
  refine ⟨d,c,u.map ι,fun j=>(b j*P j).map ι,e.unit,cost,r.mark,?_⟩
  intro j h
  obtain ⟨eq,n,t⟩:=e.sect (hb j h) (g j h)
  constructor
  · simp only [hb j h,Polynomial.map_mul]
    ring
  · dsimp only
    rw [←t]
    exact r.earn _ n eq (t.le.trans (Finset.le_sup (f:=w) h))

end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
