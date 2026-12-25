import ProximityPrize.SubmissionBinaryLower.QuadraticShift65
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option maxRecDepth 5600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.Tools65
open B6444Field
open Polynomial hiding leval
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "φ" => (algebraMap BF64 K)
def lower65:List BF64:=[(elt 14420655465752952238),(elt 4710471732561905925),(elt 10831700162888645672),(elt 12520946048692256141),(elt 6499741950313146293),(elt 3163616784797158899),(elt 8108592117424070881)]
def upper65:List BF64:=[(elt 5350820038331330747),(elt 8613978429838502255),(elt 14261670969345297925),(elt 12254737762656960975),(elt 10182419844843396460),(elt 17961042017278059423),(elt 17727181491632236913),1]
theorem sum65:high5=plus lower65 (shift 7 upper65):=by decide +kernel
def H:K[X]:=linear φ upper65
def h:K[X]:=linear φ lower65
def l:K[X]:=linear φ low5
theorem split65:linear φ high5=h+H^128:=by
 rw[sum65]
 unfold h H linear
 rw[lplus,lshift];rfl
def l2:K[X]:=linear φ (sq low5)
def l4:K[X]:=linear φ (sq (sq low5))
def h2:K[X]:=linear φ (sq lower65)
theorem sqL:l2=l^2:=by unfold l2 l linear;rw[lsq]
theorem sqLL:l4=l^4:=by unfold l4 l linear;rw[lsq,lsq,←pow_mul]
theorem sqH:h2=h^2:=by unfold h2 h linear;rw[lsq]
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.Tools65
