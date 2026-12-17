import ProximityPrize.SubmissionLower.Arc92

namespace Price92
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 320000
noncomputable section

abbrev Weights := Fin 4 → ℕ
def lensN (c x l r:ℕ) := (c-x)*l+x*r
def interpN (C:Grid) (P:Fees) (x:Grid) : ℕ :=
  lensN (C 0) (x 0)
    (lensN (C 1) (x 1) (lensN (C 2) (x 2) P.a P.b) (lensN (C 2) (x 2) P.c P.d))
    (lensN (C 1) (x 1) (lensN (C 2) (x 2) P.e P.f) (lensN (C 2) (x 2) P.g P.h))

theorem interpN_cast (C:Grid) (P:Fees) (x:Grid) (le:∀ i,x i≤C i) :
    (interpN C P x:ℤ)=interp C P x := by
  simp [interpN,lensN,interp,lens,Nat.cast_sub (le _)]
theorem interpN_cap (C:Grid) (P:Fees) : interpN C P C=vol C*P.h := by
  simp [interpN,lensN,vol];ring

def debit (r:Grid) (z:Weights) (v w:Grid) : ℕ :=
  r 0*(v 0-w 0)+r 1*(v 1-w 1)+r 2*(v 2-w 2)
  +z 0*v 0+z 1*v 2+2*z 2*v 0*v 2+z 3*v 2*v 2

def token (u:Weights) (v w:Grid) : ℕ :=
  u 0*((v 0-w 0)*w 1)
  +u 1*((v 1-w 1)*w 2+(v 2-w 2)*w 1)
  +u 2*((v 0-w 0)*w 2+(v 2-w 2)*w 0)
  +u 3*((v 2-w 2)*w 2)

def width (C:Grid) : ℕ := vol C-1+1

def gap (r:Grid) (u z:Weights) (C D:Grid) (P Q:Fees) (v w:Grid) : ℤ :=
  let c:=vol C
  let d:=width D
  ledger (fun x=>(d:ℤ)*interp C P x) (fun x=>(c:ℤ)*interp D Q x)
    (fun i=>c*d*r i) (fun i=>c*d*u i) (fun i=>c*d*z i) v w

def bill (r:Grid) (u z:Weights) (C D:Grid) (P Q:Fees) (v w:Grid) : Bool :=
  let c:=vol C
  let d:=width D
  Nat.ble (c*interpN D Q w+c*d*debit r z v w) (d*interpN C P v+c*d*token u v w)

theorem gap_ok (r:Grid) (u z:Weights) (C D:Grid) (P Q:Fees) (v w:Grid)
    (cv:∀i,v i≤C i) (dw:∀i,w i≤D i) (wv:∀i,w i≤v i) :
    bill r u z C D P Q v w=true ↔ 0≤gap r u z C D P Q v w := by
  simp only [bill,gap,Nat.ble_eq]
  rw [← Int.ofNat_le]
  push_cast
  rw [interpN_cast _ _ _ dw,interpN_cast _ _ _ cv]
  simp only [ledger,debit,token]
  push_cast [Nat.cast_sub (wv _)]
  rw [← sub_nonneg]
  convert Iff.rfl using 2
  ring

def quad (c d:ℕ) (f:ℕ→ℕ→Bool) : Bool :=
  f 0 0 && f c 0 && f c d && f d d
theorem quad_run {c d:ℕ} {f:ℕ→ℕ→Bool} (ok:quad c d f=true)
    {x y:ℕ} (a:vertex c d x y) : f x y=true := by
  simp only [quad,Bool.and_eq_true] at ok
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto

def receipts (r:Grid) (u z:Weights) (C D:Grid) (P Q:Fees) : Bool :=
  quad (C 0) (D 0) (fun a l=>
    quad (C 1) (D 1) (fun b m=>
      quad (C 2) (D 2) (fun c n=>
        bill r u z C D P Q ![a,b,c] ![l,m,n])))

theorem vertex.bounds {C D x y:ℕ} (a:vertex C D x y) (le:D≤C) :
    x≤C ∧ y≤D ∧ y≤x := by
  unfold vertex at a
  omega

theorem bill_ok {r:Grid} {u z:Weights} {C D:Grid} {P Q:Fees}
    (shrink:∀i,D i≤C i) (ok:receipts r u z C D P Q=true)
    (v w:Grid) (cv:∀i,v i≤C i) (dw:∀i,w i≤D i) (wv:∀i,w i≤v i) :
    vol C*interpN D Q w+vol C*width D*debit r z v w ≤
      width D*interpN C P v+vol C*width D*token u v w := by
  have arc:ArcBox (gap r u z C D P Q):=
    ledger_arc (interp_tilt C P (width D)) (interp_tilt D Q (vol C))
      (fun i=>vol C*width D*r i) (fun i=>vol C*width D*u i) (fun i=>vol C*width D*z i)
  apply Nat.ble_eq.mp
  apply (gap_ok r u z C D P Q v w cv dw wv).mpr
  refine interior arc shrink ?_ v w cv dw wv
  intro x y g
  unfold receipts at ok
  have h:=quad_run (quad_run (quad_run ok (g 0)) (g 1)) (g 2)
  have ex (p:Grid) : ![p 0,p 1,p 2]=p := by funext i;fin_cases i <;>rfl
  change bill r u z C D P Q ![x 0,x 1,x 2] ![y 0,y 1,y 2]=true at h
  rw [ex,ex] at h
  have b (i:Fin 3):=(g i).bounds (shrink i)
  exact (gap_ok _ _ _ _ _ _ _ _ _ (fun i=>(b i).1) (fun i=>(b i).2.1)
    (fun i=>(b i).2.2)).mp h

theorem combine {c d j k f g t s:ℕ} (dn:0<d)
    (bill:c*g+c*d*t≤d*f+c*d*s)
    (old:d*k≤g) (here:j+s≤t) : c*(j+k)≤f := by
  apply Nat.le_of_mul_le_mul_left _ dn
  suffices d*(c*(j+k))+c*d*s ≤ d*f+c*d*s by omega
  calc
    d*(c*(j+k))+c*d*s=c*(d*k)+c*d*(j+s):=by ring
    _ ≤ c*g+c*d*t := Nat.add_le_add (Nat.mul_le_mul_left _ old) (Nat.mul_le_mul_left _ here)
    _ ≤ d*f+c*d*s := bill

end
end Price92

