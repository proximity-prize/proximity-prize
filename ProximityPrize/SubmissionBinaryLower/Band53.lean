import ProximityPrize.SubmissionBinaryLower.Apply53
import ProximityPrize.SubmissionBinaryLower.JClose53
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
structure Band53 (P:ℤ) (z y j c x:ℚ):Prop where
 zn:0≤z
 mn:4*z+2*P≤y
 cap:j≤y
 cc:4*c≤4*z+y
 xx:4*x≤8*z+y
 p32:P=32→
  (64≤y ∧ y≤12736 ∧ 1152*j≤8388608+164*y) ∨
  (12800≤y ∧ y≤14016 ∧ 896*j≤6291456+149*y) ∨
  (14080≤y ∧ y≤15104 ∧ 640*j≤4194304+138*y ∧ z≤3744) ∨
  (15168≤y ∧ y≤15744 ∧ 384*j≤2097152+131*y ∧ z≤3904) ∨
  (15808≤y ∧ y≤18560 ∧ 3*j≤16819+y ∧ z≤4608) ∨
  (18624≤y)
 p64:P=64→
  (y=128 ∧ z=0 ∧ c≤0 ∧ x≤0) ∨
  (y=256 ∧ z=0 ∧ c≤0) ∨
  (384≤y ∧ y≤3072 ∧ z≤704) ∨
  (3200≤y ∧ y≤9344 ∧ 256*j≤8319+164*y) ∨
  (9472≤y ∧ y≤10880 ∧ 3*j≤8319+y) ∨
  (11008≤y)
 p128:P=128→
  (y=256 ∧ j≤278 ∧ z=0 ∧ c≤0 ∧ x≤0) ∨
  (y=512 ∧ j≤278 ∧ z=0 ∧ c≤0) ∨
  (y=768 ∧ j≤278) ∨
  (1024≤y ∧ y≤3840 ∧ 2*j+160≤y) ∨
  (4096≤y ∧ y≤6144 ∧ 2*j+z≤y+120 ∧ z≤1408) ∨
  (6400≤y)
 p256:P=256→
  (y=512 ∧ j≤1 ∧ z=0 ∧ c≤0 ∧ x≤0) ∨
  (y=1024 ∧ j≤64 ∧ z=0 ∧ c≤0) ∨
  (y=1536 ∧ j≤172) ∨
  (2048≤y ∧ y≤2560 ∧ j≤266) ∨
  (3072≤y ∧ y≤3584 ∧ j≤834) ∨
  (4096≤y ∧ y≤4608 ∧ j≤1240) ∨
  (5120≤y)
 p512:P=512→
  (y=1024 ∧ j≤1 ∧ z=0 ∧ c≤0 ∧ x≤0) ∨
  (y=2048 ∧ j≤128 ∧ z=0 ∧ c≤0) ∨
  (y=3072 ∧ j≤205) ∨
  (y=4096 ∧ 2*j+z≤2048 ∧ z≤512) ∨
  (5120≤y)
 p1024:P=1024→
  (y=2048 ∧ j≤1 ∧ z=0 ∧ c≤0 ∧ x≤0) ∨
  (4096≤y)
def Levels53 (P:ℤ):Prop:=P=32 ∨ P=64 ∨ P=128 ∨ P=256 ∨ P=512 ∨ P=1024 ∨ P=2048
theorem choose53 (j:ℕ) (H:ℤ) (eq:H=((2^j:ℕ):ℤ)) (lo:32≤H):
  Levels53 (min H 2048) ∧ Level53 (min H 2048) H ∧ min H 2048≤H:=by
 refine ⟨?_,?_,min_le_left _ _⟩
 ·unfold Levels53
  by_cases high:11≤j
  ·have a:(2:ℕ)^11≤2^j:=Nat.pow_le_pow_right (by decide) high
   omega
  have low:5≤j:=by
   by_contra h
   have a:(2:ℕ)^j≤2^4:=Nat.pow_le_pow_right (by decide) (by omega)
   omega
  have top:j≤10:=by omega
  interval_cases j <;> norm_num at eq <;> omega
 ·unfold Level53
  split <;> omega
theorem band53 {H z y j c x:ℤ} (caps:B6444Jet.Joint53 H z y j)
  (zn:0≤z) (mn:4*z+2*H≤y) (cc:4*c≤4*z+y) (xx:4*x≤8*z+y)
  (dz:H∣z) (dy:2*H∣y) (dc:2*H∣c) (dx:H∣x) :
  Band53 (min H 2048) z y j c x:=by
 have hle:=min_le_left H 2048
 have mb:4*z+2*min H 2048≤y:=by omega
 refine ⟨by exact_mod_cast zn,by exact_mod_cast mb,by exact_mod_cast caps.direct,
  by exact_mod_cast cc,by exact_mod_cast xx,?_,?_,?_,?_,?_,?_⟩
 ·intro hp
  have eq:H=32:=by omega
  have h:=caps.p32 eq
  clear * - h eq mn cc xx dz dy dc dx zn
  subst H
  have local53:
    (64≤y ∧ y≤12736 ∧ 1152*j≤8388608+164*y) ∨
    (12800≤y ∧ y≤14016 ∧ 896*j≤6291456+149*y) ∨
    (14080≤y ∧ y≤15104 ∧ 640*j≤4194304+138*y ∧ z≤3744) ∨
    (15168≤y ∧ y≤15744 ∧ 384*j≤2097152+131*y ∧ z≤3904) ∨
    (15808≤y ∧ y≤18560 ∧ 3*j≤16819+y ∧ z≤4608) ∨
    (18624≤y):=by
   rcases h with h|h|h|h|h|h <;> omega
  exact_mod_cast local53
 ·intro hp
  have eq:H=64:=by omega
  have h:=caps.p64 eq
  clear * - h eq mn cc xx dz dy dc dx zn
  subst H
  have local53:
    (y=128 ∧ z=0 ∧ c≤0 ∧ x≤0) ∨
    (y=256 ∧ z=0 ∧ c≤0) ∨
    (384≤y ∧ y≤3072 ∧ z≤704) ∨
    (3200≤y ∧ y≤9344 ∧ 256*j≤8319+164*y) ∨
    (9472≤y ∧ y≤10880 ∧ 3*j≤8319+y) ∨
    (11008≤y):=by
   rcases h with h|h|h|h <;> omega
  exact_mod_cast local53
 ·intro hp
  have eq:H=128:=by omega
  have h:=caps.p128 eq
  clear * - h eq mn cc xx dz dy dc dx zn
  subst H
  have local53:
    (y=256 ∧ j≤278 ∧ z=0 ∧ c≤0 ∧ x≤0) ∨
    (y=512 ∧ j≤278 ∧ z=0 ∧ c≤0) ∨
    (y=768 ∧ j≤278) ∨
    (1024≤y ∧ y≤3840 ∧ 2*j+160≤y) ∨
    (4096≤y ∧ y≤6144 ∧ 2*j+z≤y+120 ∧ z≤1408) ∨
    (6400≤y):=by
   rcases h with h|h|h|h <;> omega
  exact_mod_cast local53
 ·intro hp
  have eq:H=256:=by omega
  have h:=caps.p256 eq
  clear * - h eq mn cc xx dz dy dc dx zn
  subst H
  have local53:
    (y=512 ∧ j≤1 ∧ z=0 ∧ c≤0 ∧ x≤0) ∨
    (y=1024 ∧ j≤64 ∧ z=0 ∧ c≤0) ∨
    (y=1536 ∧ j≤172) ∨
    (2048≤y ∧ y≤2560 ∧ j≤266) ∨
    (3072≤y ∧ y≤3584 ∧ j≤834) ∨
    (4096≤y ∧ y≤4608 ∧ j≤1240) ∨
    (5120≤y):=by
   rcases h with h|h|h|h|h|h|h <;> omega
  exact_mod_cast local53
 ·intro hp
  have eq:H=512:=by omega
  have h:=caps.p512 eq
  clear * - h eq mn cc xx dz dy dc dx zn
  subst H
  have local53:
    (y=1024 ∧ j≤1 ∧ z=0 ∧ c≤0 ∧ x≤0) ∨
    (y=2048 ∧ j≤128 ∧ z=0 ∧ c≤0) ∨
    (y=3072 ∧ j≤205) ∨
    (y=4096 ∧ 2*j+z≤2048 ∧ z≤512) ∨
    (5120≤y):=by
   rcases h with h|h|h|h|h <;> omega
  exact_mod_cast local53
 ·intro hp
  have eq:H=1024:=by omega
  have h:=caps.p1024 eq
  clear * - h eq mn cc xx dz dy dc dx zn
  subst H
  have local53:
    (y=2048 ∧ j≤1 ∧ z=0 ∧ c≤0 ∧ x≤0) ∨
    (4096≤y):=by
   rcases h with h|h <;> omega
  exact_mod_cast local53
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
theorem sourceParts53 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (bn:D.gj 1≠0) (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<480221)
  (j:ℕ) (J e:K[X]) (gd:A.secondG B=J^(2^j)) (ed:B.den=e^(2^j)) (sites:Finset L):
  let H:=((2^j:ℕ):ℤ)
  let z:ℤ:=B.den.natDegree
  let y:ℤ:=(alphaY (C A.eta) B.num B.den).natDegree
  4*z+2*H≤y ∧ H∣z ∧ 2*H∣y ∧ 2*H∣∑ x∈sites,terminalDerivativeCharge j J x:=by
 intro H z y
 have hj:=A.locator_height_le_6422 B bn width j J e gd ed
 obtain ⟨low,high,ld,_,split⟩:=native_locator_exact_split j hj
 have deg:=A.locator_degree_exact_6422 B j J e gd ed low high ld split
 have de:z=H*(e.natDegree:ℤ):=by unfold z H;rw [ed,natDegree_pow,Nat.cast_mul]
 have val:y=max (2*H+4*z) (4*H*((J+high*e).natDegree:ℤ)):=by
  unfold y z H
  rw [deg,pow_add]
  push_cast
  ring_nf
 refine ⟨?_,⟨_,de⟩,?_,?_⟩
 ·rw [val,add_comm]
  exact le_max_left _ _
 ·rw [val,de]
  rcases le_total (2*H+4*(H*(e.natDegree:ℤ))) (4*H*((J+high*e).natDegree:ℤ)) with le|le
  ·rw [max_eq_right le]
   exact ⟨2*((J+high*e).natDegree:ℤ),by ring⟩
  rw [max_eq_left le]
  exact ⟨1+2*(e.natDegree:ℤ),by ring⟩
 ·apply Finset.dvd_sum
  intro x _
  let m:ℤ:=(J.map (algebraMap K L)).rootMultiplicity x
  have dvd:2∣m-m%2:=by omega
  obtain ⟨k,hk⟩:=dvd
  change 2*H∣H*(m-m%2)
  exact ⟨k,by rw [hk];ring⟩
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
