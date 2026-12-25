import ProximityPrize.SubmissionBinaryLower.JConic65
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.R67
open B6444Field Polynomial Narrow52
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

def rowU:List BF64:=[elt 1303618024835544134,elt 5684479608514716914,elt 14794250692487772167,elt 3932708424563777137,elt 14419344604273111850,elt 17767548665829407787]
def rowV:List BF64:=[elt 15280965353600664308,elt 16603442231987070788,elt 1915903065863907817,elt 12016253143573823205,elt 7214403359884645075]
def rowZ:List BF64:=[elt 14301461738089283277,elt 5492276394380966289,elt 13628259470826628925,elt 14971874567122902241]
private theorem lowSplit : B6444Field.sq low5=plus (plus rowU (B6444Field.scale (elt 7912219416426136313) low5)) (B6444Field.shift 7 [elt 18433010755362860723]):=by decide +kernel
private theorem midSplit : B6444Field.sq rowU=plus (plus rowV (B6444Field.scale (elt 1387671194695260064) low5)) (B6444Field.scale (elt 13754472596262200021) rowU):=by decide +kernel
private theorem topSplit : base52=plus (plus (plus (B6444Field.scale (elt 12569172795180910173) low5) (B6444Field.scale (elt 11811154227172110532) rowU)) (B6444Field.scale (elt 10876024392548676657) rowV)) rowZ:=by decide +kernel

structure Basis (l y:F[X]) where
 u : F[X]
 v : F[X]
 z : F[X]
 q : F[X]
 a : F
 b : F
 c : F
 d : F
 e : F
 g : F
 dl : l.natDegree=64
 du : u.natDegree=32
 dv : v.natDegree=16
 dz : z.natDegree=8
 low : l^2=u+C a*l+q^128
 mid : u^2=v+C b*l+C c*u
 top : y=C d*l+C e*u+C g*v+z

def basis (η:BF64 →+* F):Basis (linear η low5) (linear η base52) where
 u:=linear η rowU
 v:=linear η rowV
 z:=linear η rowZ
 q:=linear η [elt 18433010755362860723]
 a:=η (elt 7912219416426136313)
 b:=η (elt 1387671194695260064)
 c:=η (elt 13754472596262200021)
 d:=η (elt 12569172795180910173)
 e:=η (elt 11811154227172110532)
 g:=η (elt 10876024392548676657)
 dl:=linear_degree η low5 6 (by decide) (by decide +kernel)
 du:=linear_degree η rowU 5 (by decide) (by decide +kernel)
 dv:=linear_degree η rowV 4 (by decide) (by decide +kernel)
 dz:=linear_degree η rowZ 3 (by decide) (by decide +kernel)
 low:=by
  unfold linear
  rw[←lsq,lowSplit,lplus,lplus,lscale,lshift]
  rfl
 mid:=by
  unfold linear
  rw[←lsq,midSplit,lplus,lplus,lscale,lscale]
  rfl
 top:=by
  unfold linear
  conv => lhs;rw[topSplit,lplus,lplus,lplus,lscale,lscale,lscale]
  rfl
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.R67
