import ProximityPrize.SubmissionBinaryLower.Levels67
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
open B6444Field Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2] (η:BF64 →+* F)

def rowY:List BF64:=[elt 18433010755362860723,elt 8556972696170984457,elt 11821946058436123297,elt 9987272087023918810,elt 17238781532404800204,elt 17990884516848347489]
def rowH:List BF64:=[elt 2774053160146792314,elt 8031593149098091057,elt 1626954117443241611,elt 6945055332103790914,elt 9896383770254419902,elt 16930338137087454346,elt 9184863446473525817,elt 16213640378404798014,elt 18050574894283569328,elt 1]
def rowT:List BF64:=[elt 16819956056692186561,elt 9270484580301123792,elt 1863629968400869734,elt 15601605607791515073,elt 7342153488776947098]
def rowZ:List BF64:=[elt 17403365362646950789,elt 3027368343805186331,elt 5370330777261878818,elt 10950438356955336862]
private theorem splitH:highIndex4=plus rowY (B6444Field.shift 6 rowH):=by decide +kernel
private theorem splitL:B6444Field.sq lowIndex4=plus (plus rowT (B6444Field.scale (elt 10555525045555184428) lowIndex4)) (B6444Field.shift 6 [elt 3219054769039023589]):=by decide +kernel
private theorem splitY:rowY=plus (plus (B6444Field.scale (elt 9966186532851526947) lowIndex4) (B6444Field.scale (elt 13452271917889840253) rowT)) rowZ:=by decide +kernel

theorem high67:linear η highIndex4=linear η rowY+(linear η rowH)^64:=by
 unfold linear
 rw[splitH,lplus,lshift]
 rfl

theorem degH67:(linear η rowH).natDegree=512:=
 linear_degree η rowH 9 (by decide) (by decide +kernel)

def shape67:Shape (linear η lowIndex4) (linear η rowY) where
 t:=linear η rowT
 z:=linear η rowZ
 β:=η (elt 10555525045555184428)
 γ:=η (elt 9966186532851526947)
 δ:=η (elt 13452271917889840253)
 q:=(linear η [elt 3219054769039023589])^64
 dl:=linear_degree η lowIndex4 5 (by decide) (by decide +kernel)
 dy:=linear_degree η rowY 5 (by decide) (by decide +kernel)
 dt:=linear_degree η rowT 4 (by decide) (by decide +kernel)
 dz:=linear_degree η rowZ 3 (by decide) (by decide +kernel)
 dq:=⟨_,rfl⟩
 qd:=by rw[natDegree_pow];exact Nat.mul_le_mul_left 64 (linear_degree_le η _ 0 (by decide))
 low:=by
  unfold linear
  rw[←lsq,splitL,lplus,lplus,lscale,lshift]
  rfl
 high:=by
  unfold linear
  conv => lhs;rw[splitY,lplus,lplus,lscale,lscale]
  rfl

theorem derivLinear67 (xs:List BF64):derivative (linear η xs)=C (η (atIndex xs 0)):=by
 cases xs with
 | nil=>simp [linear,B6444Field.leval,atIndex]
 | cons a as=>
  rw[linear_cons,derivative_add,derivative_C_mul,derivative_X,derivative_expand]
  rw[CharP.cast_eq_zero (R:=F[X]) 2];simp [atIndex]

theorem derivLow67:∃ a:F,a≠0 ∧ derivative (linear η lowIndex4)=C a:=
 ⟨_, (map_ne_zero η).mpr (show atIndex lowIndex4 0≠0 from by decide +kernel),derivLinear67 η _⟩
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
