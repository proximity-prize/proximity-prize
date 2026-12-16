import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveRes47
import ProximityPrize.SubmissionBinaryLower.FourthConPin47
import ProximityPrize.SubmissionBinaryLower.PackOfFourthTVal47

-- Source unit FourthRoof47.lean
section UnitOfFourthRoof47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}


attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced
namespace Roof47
variable (v:p.Reduced)

def gap (z y:K) := LinearJet.x q z+LinearJet.x q y
def mix (z y:K) := j.A*(gap (q:=q) z y)^2*v.V^4+
    f.H*p.g*v.t^2*v.V^2*p.r z^2*p.r y^2

theorem gapn (hq:q=1∨q=2) {y z:K} (ne:y≠z) : gap (q:=q) y z≠0 := by
  intro e
  have t:=congrArg (fun p:K[X]=>p^2) e
  unfold gap at t
  change (LinearJet.x q y+LinearJet.x q z)^2=0^2 at t
  rw [add_pow_char _ _ 2,zero_pow (by decide : 2≠0)] at t
  apply (zc47_unit hq ne).ne_zero
  rw [sub_eq_add_neg,CharTwo.neg_eq]
  exact t

theorem gapd (z y:K) : (gap (q:=q) z y).natDegree=0 :=
  Nat.eq_zero_of_le_zero ((natDegree_add_le _ _).trans (by simp [LinearJet.x]))

theorem mixlow (hq:q=1∨q=2) {z y:K} (ne:z≠y)
    {d m:ℕ} (a:(p.r z).natDegree=d) (b:(p.r y).natDegree=d)
    (l:(j.Pz z).natDegree≤ m) (r:(j.Pz y).natDegree≤ m) :
    (mix v z y).natDegree≤4*d+4*v.t.natDegree+m := by
  have eq : gap (q:=q) z y^2*mix v z y=
      p.r y^4*v.t^4*j.Pz z+p.r z^4*v.t^4*j.Pz y := by
    have e:=v.pol z y
    rw [add_assoc] at e
    have u:=(eq_neg_of_add_eq_zero_right e).trans (CharTwo.neg_eq _)
    rw [←u]
    unfold mix LinearJet.Pencil.Reduced.u gap
    ring
  by_cases n:mix v z y=0
  · rw [n,natDegree_zero];omega
  apply (natDegree_le_of_dvd (dvd_mul_left _ (gap (q:=q) z y^2)) (mul_ne_zero
    (pow_ne_zero 2 (gapn hq ne)) n)).trans
  rw [eq]
  have c (w k:K) (s:(p.r w).natDegree=d) (h:(j.Pz k).natDegree≤ m) :
      (p.r w^4*v.t^4*j.Pz k).natDegree≤4*d+4*v.t.natDegree+m :=
    natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (by simp [s,natDegree_pow])) h)
  exact (natDegree_add_le _ _).trans (max_le (c y z b l) (c z y a r))

theorem cancel (z y w:K) :
    mix v z y*p.r w^2 + mix v z w*p.r y^2 = j.A*v.V^4*gap (q:=q) y w^2*p.r z^2 := by
  have eq:gap (q:=q) z y*p.r w+gap (q:=q) z w*p.r y=gap (q:=q) y w*p.r z := by
    unfold gap LinearJet.Pencil.r
    linear_combination (LinearJet.x q z*p.r₀+LinearJet.x q y*LinearJet.x q w*p.r₁)*
      CharTwo.two_eq_zero (R:=K[X])
  have e:=congrArg (fun q:K[X]=>q^2) eq
  change (_+_)^2=(_*_)^2 at e
  rw [add_pow_char _ _ 2] at e
  unfold mix
  linear_combination j.A*v.V^4*e+
    f.H*p.g*v.t^2*v.V^2*p.r z^2*p.r y^2*p.r w^2*CharTwo.two_eq_zero (R:=K[X])
end Roof47
end LinearJet.Pencil.Reduced

end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthRoof47

-- Source unit FourthRoofTriple47.lean
section UnitOfFourthRoofTriple47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}


attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced
namespace Roof47
variable (v:p.Reduced)

theorem triple (hq:q=1∨q=2) {z y x:K}
    (zn:p.Good z) (yn:p.Good y)
    (zy:z≠y) (zx:z≠x) (yx:y≠x) {d m:ℕ}
    (a:(p.r z).natDegree=d) (b:(p.r y).natDegree=d) (c:(p.r x).natDegree=d)
    (l:(j.Pz z).natDegree≤ m) (r:(j.Pz y).natDegree≤ m) (s:(j.Pz x).natDegree≤ m)
    (vn:v.V≠0) :
    j.A.natDegree+4*v.V.natDegree≤4*d+4*v.t.natDegree+m ∧
    f.H.natDegree+p.g.natDegree+2*v.V.natDegree≤2*v.t.natDegree+m := by
  have E:=mixlow v hq zy a b l r
  have F:=mixlow v hq zx a c l s
  have v4n:=pow_ne_zero 4 vn
  have un:=mul_ne_zero j.an v4n
  have R:=(natDegree_add_le _ _).trans (max_le_max
    (natDegree_mul_le.trans (Nat.add_le_add E (le_refl (p.r x^2).natDegree)))
    (natDegree_mul_le.trans (Nat.add_le_add F (le_refl (p.r y^2).natDegree))))
  rw [cancel,natDegree_mul (mul_ne_zero un (pow_ne_zero 2 (gapn hq yx))) (pow_ne_zero 2 zn.rn),
    natDegree_mul un (pow_ne_zero 2 (gapn hq yx)),natDegree_mul j.an v4n] at R
  simp only [natDegree_pow,gapd,a,b,c] at R
  have base:j.A.natDegree+4*v.V.natDegree≤4*d+4*v.t.natDegree+m:=by omega
  have K₁:=natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le
    (p:=j.A) (q:=gap (q:=q) z y^2)) (le_refl (v.V^4).natDegree))
  have L:=(natDegree_sub_le _ _).trans (max_le_max E K₁)
  unfold mix at L
  rw [add_sub_cancel_left] at L
  have n₀:=mul_ne_zero f.hn p.gn
  have n₁:=mul_ne_zero n₀ (pow_ne_zero 2 v.tn)
  have n₂:=mul_ne_zero n₁ (pow_ne_zero 2 vn)
  have n₃:=mul_ne_zero n₂ (pow_ne_zero 2 zn.rn)
  rw [natDegree_mul n₃ (pow_ne_zero 2 yn.rn),natDegree_mul n₂ (pow_ne_zero 2 zn.rn),
    natDegree_mul n₁ (pow_ne_zero 2 vn),natDegree_mul n₀ (pow_ne_zero 2 v.tn),
    natDegree_mul f.hn p.gn] at L
  simp only [natDegree_pow,gapd,a,b] at L
  exact ⟨base,by omega⟩

def excess (v:p.Reduced) (z:K) := v.V.natDegree-((p.r z).natDegree+v.t.natDegree+wY)
def safe (v:p.Reduced) (g:Model u₀ u₁ q) (z:K) : Prop :=
  (f.a z).natDegree+4*excess v z≤ g.WF-5242874 ∧
  (f.H*f.b z).natDegree+2*excess v z≤ g.WF-5242874+2*wY
end Roof47
end LinearJet.Pencil.Reduced

end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthRoofTriple47

-- Source unit FourthRoofSafe47.lean
section UnitOfFourthRoofSafe47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}


attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced
namespace Roof47
variable (v:p.Reduced)

theorem safe_from (X₀:Pin f w g P Az) (hq:q=1∨q=2) (u:p.FlatFamily) {z y x:K}
    (zn:z∈u.U) (yn:y∈u.U) (xn:x∈u.U)
    (zy:z≠y) (zx:z≠x) (yx:y≠x)
    (hy:(j.h z).natDegree≤(j.h y).natDegree)
    (hx:(j.h z).natDegree≤(j.h x).natDegree) : safe v g z := by
  let k:=g.WF-5242874
  let m:=k+4*wY-(j.h z).natDegree
  have axis (w:K) (h:w∈u.U) : (f.a w).natDegree≤ k ∧
      (f.H*f.b w).natDegree≤ k+2*wY ∧ (f.c w).natDegree≤ k+4*wY := by
    have mem:=(u.good w h).mem
    have d:=degABC (X₀.d w mem).D
    rw [←X₀.a,←X₀.b,←X₀.c,cost,(X₀.d w mem).weight] at d
    have c:g.WF + 1 - 5*wY=k:=by
      change g.WF.succ-(5242874:ℕ).succ=g.WF-5242874
      exact Nat.succ_sub_succ _ _
    rwa [c] at d
  have low (w:K) (h:w∈u.U) (hh:(j.h z).natDegree≤(j.h w).natDegree) : (j.Pz w).natDegree≤ m := by
    have t:=(axis w h).2.2
    have mem:=(u.good w h).mem
    by_cases zero:j.Pz w=0
    · simp [zero]
    rw [show f.c w=j.h w*j.Pz w from j.ec w mem,natDegree_mul (j.hn w mem) zero] at t
    unfold m
    omega
  have a:=axis z zn
  unfold safe
  by_cases e:excess v z=0
  · rw [e];exact ⟨by simpa [k] using a.1,by simpa [k] using a.2.1⟩
  have vn:v.V≠0:=by intro t;simp [excess,t] at e
  have zg:=u.good z zn
  obtain ⟨E,F⟩:=triple v hq zg (u.good y yn) zy zx yx rfl (u.same y yn z zn)
    (u.same x xn z zn) (low z zn le_rfl) (low y yn hy) (low x xn hx) vn
  have h:=j.hn _ zg.mem
  have ad:(f.a z).natDegree=(j.h z).natDegree+j.A.natDegree:=by rw [j.ea _ zg.mem,natDegree_mul h j.an]
  have bd:(f.H*f.b z).natDegree=f.H.natDegree+((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree):=by
    rw [p.br _ zg.mem,natDegree_mul f.hn
      (mul_ne_zero (mul_ne_zero h p.gn) (pow_ne_zero _ zg.rn)),
      natDegree_mul (mul_ne_zero h p.gn) (pow_ne_zero _ zg.rn),
      natDegree_mul h p.gn,natDegree_pow]
  unfold m at E F
  unfold k at E F a
  unfold excess at e ⊢
  omega

theorem roof (X₀:Pin f w g P Az) (hq:q=1∨q=2) (u:p.FlatFamily) :
    ∃U⊆u.U,u.U.card≤ U.card+2 ∧ ∀z∈U,safe v g z := by
  let L:=u.U.filter (fun z=>¬safe v g z)
  have k:L.card≤2 := by
    by_contra! h
    obtain ⟨z,hz,m⟩:=Finset.exists_min_image L (fun x=>(j.h x).natDegree)
      (Finset.card_pos.mp (by omega))
    have l:=Finset.card_erase_add_one hz
    obtain ⟨y,hy⟩:=Finset.card_pos.mp (by omega:0<(L.erase z).card)
    have r:=Finset.card_erase_add_one hy
    obtain ⟨x,hx⟩:=Finset.card_pos.mp (by omega:0<((L.erase z).erase y).card)
    obtain ⟨yx,hx⟩:=Finset.mem_erase.mp hx
    obtain ⟨zx,cx⟩:=Finset.mem_erase.mp hx
    obtain ⟨zy,cy⟩:=Finset.mem_erase.mp hy
    obtain ⟨cz,n⟩:=Finset.mem_filter.mp hz
    exact n (safe_from v X₀ hq u cz (Finset.mem_filter.mp cy).1 (Finset.mem_filter.mp cx).1
      zy.symm zx.symm yx.symm (m y cy) (m x cx))
  refine ⟨u.U.filter (safe v g),Finset.filter_subset _ _,?_,fun _ h=>(Finset.mem_filter.mp h).2⟩
  have:=Finset.card_filter_add_card_filter_not (s:=u.U) (safe v g)
  unfold L at k
  omega
end Roof47
end LinearJet.Pencil.Reduced

end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthRoofSafe47

-- Source unit FourthAnchor47.lean
section UnitOfFourthAnchor47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}


attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace Anchor47

theorem swap (L:Finset K) (l:L.Nonempty) (M:ℕ)
    (ok:K→ K→ Prop) [∀z y,Decidable (ok z y)]
    (v:∀y∈L,∃V⊆L,L.card≤ V.card+M ∧ ∀z∈V,ok z y) :
    ∃z∈L,∃V⊆L,L.card≤ V.card+M ∧ ∀y∈V,ok z y := by
  let c:=fun z=> (L.filter (fun y=>ok z y)).card
  let d:=fun y=> (L.filter (fun z=>ok z y)).card
  have eq:(∑z∈L,c z)=∑y∈L,d y := by
    unfold c d
    simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
    rw [Finset.sum_comm]
  obtain ⟨z,hz,b⟩:=Finset.exists_max_image L c l
  have e:L.card*L.card≤ L.card*(c z+M) := by
    calc
      _ = ∑ _y∈L,L.card := by simp
      _ ≤ ∑ y∈L,(d y+M) := Finset.sum_le_sum fun y hy=>by
        obtain ⟨V,sub,sz,t⟩:=v y hy
        exact sz.trans (Nat.add_le_add_right
          (Finset.card_le_card (fun x hx=>Finset.mem_filter.mpr ⟨sub hx,t _ hx⟩ : V⊆_)) _)
      _ = ∑ a∈L,(c a+M) := by rw [Finset.sum_add_distrib,Finset.sum_add_distrib,eq]
      _ ≤ ∑ _a∈L,(c z+M) := Finset.sum_le_sum fun a ha=>Nat.add_le_add_right (b _ ha) _
      _ = _ := by simp
  exact ⟨z,hz,L.filter (fun y=>ok z y),Finset.filter_subset _ _,
    Nat.le_of_mul_le_mul_left e (Finset.card_pos.mpr l),fun _ h=>(Finset.mem_filter.mp h).2⟩

def graph (w:f.Rich) (z:K) := f.a z*(w.P z)^4+f.H*f.b z*(w.P z)^2+f.c z

theorem deg (w:f.Rich) (y:K) (hy:y∈S) : (graph w y).natDegree≤4502302 := by
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ((f.cd y hy).trans (by decide))
  · apply natDegree_mul_le.trans
    have := f.ad y hy
    rw [natDegree_pow]
    have := w.pd y hy
    omega
  · apply natDegree_mul_le.trans
    have := (natDegree_mul_le (p:=f.H) (q:=f.b y)).trans (Nat.add_le_add f.hu (f.bd y hy))
    rw [natDegree_pow]
    have := w.pd y hy
    omega

end Anchor47
namespace LinearJet.Pencil.Reduced
variable (v:p.Reduced)
open Anchor47

structure Chosen {v:p.Reduced} {w:f.Rich} (u:v.Equiv w) (g:Model u₀ u₁ q) (B:K→ K[X]) : Prop where
  rn : IsCoprime (p.r u.z) Ndom
  rt : IsCoprime (p.r u.z) v.t
  ra : IsCoprime (p.r u.z) j.A
  safe : Roof47.safe v g u.z
  cover : ∃U⊆u.V,u.V.card≤ U.card+55000000 ∧
    ∀y∈U,IsCoprime (p.r u.z) (p.xh y*graph w y*B y) ∧ Roof47.safe v g y

theorem choose_anchor47 (w:f.Rich) (wide:f.Wider) (hq:q=1∨q=2) (u:p.FlatFamily)
    (pin:Pin f w g P Az) (B:K→ K[X]) (ok:∀y:K,p.Good y→ B y≠0∧(B y).natDegree≤40000000) :
    ∃e:v.Equiv w, Chosen e g B := by
  have sz := u.size
  have cost := u.loss
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0< u.U.card)
  have nx : p.xh x≠0 := mul_ne_zero (j.hn x (u.good x hx).mem) (u.good x hx).rn
  obtain ⟨F₀,fsub,fsz,roof⟩:=Roof47.roof v pin hq u
  obtain ⟨W,subF,szW,cop⟩ := p.clean hq F₀ _ nx
  have sub:=subF.trans fsub
  have := p.xhd (u.good x hx)
  have nn : Ndom≠0 := by
    intro e
    simpa [e] using locator_degree
  obtain ⟨L,sl,szl,cl⟩:=p.clean hq W _ (mul_ne_zero nn (mul_ne_zero v.tn j.an))
  have td:=v.td wide (u.good x hx)
  have ad:=j.ad
  rw [natDegree_mul nn (mul_ne_zero v.tn j.an),natDegree_mul v.tn j.an,locator_degree] at szl
  have lu:L⊆u.U:=sl.trans sub
  have lo (y:K) (hy:y∈L) :
      ∃W⊆L,L.card≤ W.card+44700000 ∧ ∀z∈W,IsCoprime (p.r z) (p.xh y*graph w y*B y) := by
    have gh:=u.good y (lu hy)
    have xn:p.xh y≠0:=mul_ne_zero (j.hn y gh.mem) gh.rn
    have fn:graph w y≠0:=w.fn y gh.mem
    obtain ⟨bn,bd⟩:=ok y gh
    obtain ⟨V,st,k,l⟩:=p.clean hq L _ (mul_ne_zero (mul_ne_zero xn fn) bn)
    rw [natDegree_mul (mul_ne_zero xn fn) bn,natDegree_mul xn fn] at k
    have := p.xhd gh
    have := Anchor47.deg w y gh.mem
    exact ⟨V,st,by omega,l⟩
  obtain ⟨z,hzL,V,sv,szv,gv⟩:=Anchor47.swap L (Finset.card_pos.mp (by omega)) 44700000
    (fun z y=> IsCoprime (p.r z) (p.xh y*graph w y*B y)) lo
  have hz' := sl hzL
  have hz := sub hz'
  have zg := u.good z hz
  have reg := p.regular_of z x (u.flat z hz x hx) (cop z hz')
  have solve (T:Finset K) (sub:T⊆u.U) (sz:48000000≤ T.card) (loss:S.card≤ T.card+22000000)
      (ce:∀y∈T,v.cE w z y=0) : ∃e:v.Equiv w, Chosen e g B :=
    ⟨⟨z,T,sz,loss,zg,reg,fun y hy => u.good y (sub hy),fun y hy => u.same z hz y (sub hy),
      fun y hy => u.flat z hz y (sub hy),ce,fun y hy => v.azero w wide zg
       (u.good y (sub hy)) (u.same z hz y (sub hy)) (u.flat z hz y (sub hy)) (ce y hy)⟩,
       (cl z hzL).of_mul_right_left,(cl z hzL).of_mul_right_right.of_mul_right_left,
       (cl z hzL).of_mul_right_right.of_mul_right_right,roof _ (subF hz'),T∩V,Finset.inter_subset_left,by
         have le:=Finset.card_le_card (Finset.union_subset sub (sv.trans lu))
         have eq:=Finset.card_union_add_card_inter T V
         change T.card≤(T∩V).card+55000000
         omega,fun y hy=>⟨gv y (Finset.mem_inter.mp hy).2,roof y (subF (sl (sv (Finset.mem_inter.mp hy).2)))⟩⟩
  by_cases all : ∀y∈u.U,v.cE w z y=0
  · exact solve u.U Finset.Subset.rfl (by omega) (by omega) all
  push Not at all
  obtain ⟨t,ht,et⟩ := all
  obtain ⟨a⟩ := v.ratio w zg (u.good t ht) (u.same z hz t ht) (u.flat z hz t ht)
  obtain ⟨T,st,szT,ct⟩ := p.clean hq u.U _ (a.dn et)
  have := a.dsmall wide
  apply solve T st (by omega) (by omega)
  intro y hy
  obtain ⟨b⟩ := v.ratio w zg (u.good y (st hy)) (u.same z hz y (st hy)) (u.flat z hz y (st hy))
  by_contra n
  exact b.not_two a wide reg (ct y hy) n

end LinearJet.Pencil.Reduced

end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthAnchor47

-- Source unit FourthMoveProfile47.lean
section UnitOfFourthMoveProfile47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}


attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace Anchor47

theorem separate (R H:K[X]) (n:H≠0) (k:ℕ) (d:H.natDegree≤ k) :
    ∃U V:K[X],H=U*V∧U∣R^k∧IsCoprime R V := by
  induction k generalizing H with
  | zero =>
    have u: IsUnit H:=(unit47 n).mpr (by omega)
    obtain ⟨b,hb⟩:=isUnit_iff_exists_inv.mp u
    exact ⟨1,H,by simp,one_dvd _,0,b,by rw [zero_mul,zero_add,mul_comm,hb]⟩
  | succ k ih =>
    obtain ⟨g,r,t,gn,c,er,et⟩:=Span47.split_pair (A:=R) (B:=H) (Or.inr n)
    by_cases h:g.natDegree=0
    · obtain ⟨b,hb⟩:=isUnit_iff_exists_inv.mp ((unit47 gn).mpr h)
      have cp:IsCoprime g t:=⟨b,0,by rw [zero_mul,add_zero,mul_comm,hb]⟩
      refine ⟨g,t,et,(show g∣R from ⟨r,er⟩).trans (dvd_pow_self _ (by omega)),?_⟩
      rw [er]
      exact cp.mul_left c
    · have nt:=right_ne_zero_of_mul (et ▸ n : g*t≠0)
      rw [et,natDegree_mul gn nt] at d
      obtain ⟨U,V,e,a,b⟩:=ih t nt (by omega)
      exact ⟨g*U,V,by rw [et,e,mul_assoc],by rw [pow_succ'];exact mul_dvd_mul ⟨r,er⟩ a,b⟩
end Anchor47

namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
open Anchor47
theorem movdivbig (x:Pin f w g P Az) {y:K} (hy:y∈u.V)
    (cop:IsCoprime (p.r u.z) (p.xh y)) {U:K[X]} (hu:U∣j.h u.z) (ur:U∣p.r u.z^84573) :
    p.r u.z^20*U^9∣(x.d u.z u.hz.mem).D.ResY := by
  have d:IsCoprime U (p.xh y):=(show IsCoprime (p.r u.z^84573) (p.xh y) from cop.pow_left).of_isCoprime_of_dvd_left ur
  have ct : IsCoprime (p.r u.z^20*U^9) ((j.h y)^9*(p.r y)^20) :=
    ((cop.of_mul_right_left.pow).mul_right cop.of_mul_right_right.pow).mul_left
    ((d.of_mul_right_left.pow).mul_right d.of_mul_right_right.pow)
  apply ct.dvd_of_dvd_mul_left
  rw [←u.resmove x hy,mul_comm (j.h u.z^9)]
  exact dvd_mul_of_dvd_left (mul_dvd_mul dvd_rfl (pow_dvd_pow_of_dvd hu _)) _

theorem formGraph (p:j.Pencil) (w:f.Rich) {y:K} (hy:y∈S) :
    graph w y=j.h y*p.form y (w.P y) 1 := by
  rw [graph,j.ea _ hy,p.br _ hy,show f.c y=j.h y*j.Pz y from j.ec y hy,
    LinearJet.Pencil.form]
  ring

theorem hu_four (x:Pin f w g P Az) {y:K} (hy:y∈u.V) :
    liftH (x.d u.z u.hz.mem).D (u.numer y) (u.denom y)=
      j.h u.z*((p.r u.z)^4*v.t^4*p.form y (w.P y) 1) := by
  rw [←x.hform p,←v.form_pull y u.z,mul_one,mul_one]
  have e:v.u y u.z=v.u u.z y:=by unfold LinearJet.Pencil.Reduced.u;rw [add_comm]
  rw [e]
  rfl

theorem hprofile (x:Pin f w g P Az) {B:K→ K[X]} (ch:Chosen u g B) {y:K} (hy:y∈u.V)
    (cop:IsCoprime (p.r u.z) (graph w y)) {U l:K[X]} (hu:j.h u.z=U*l) (hc:IsCoprime (p.r u.z) l) :
    let b:=liftH (x.d u.z u.hz.mem).D (u.numer y) (u.denom y)
    b≠0 ∧ ∃M:K[X],b=p.r u.z^4*U*M∧IsCoprime M (p.r u.z) := by
  have n:=w.fn y (u.good y hy).mem
  change graph w y≠0 at n
  rw [formGraph p w (u.good y hy).mem] at n cop
  dsimp only
  rw [u.hu_four x hy]
  refine ⟨mul_ne_zero (j.hn u.z u.hz.mem) (mul_ne_zero
    (mul_ne_zero (pow_ne_zero 4 u.hz.rn) (pow_ne_zero 4 v.tn)) (right_ne_zero_of_mul n)),
    l*v.t^4*p.form y (w.P y) 1,by rw [hu];ring,?_⟩
  exact ((hc.mul_right ch.rt.pow_right).mul_right cop.of_mul_right_right).symm
end LinearJet.Pencil.Reduced.Equiv

end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthMoveProfile47
