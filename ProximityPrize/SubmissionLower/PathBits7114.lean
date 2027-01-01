import ProximityPrize.SubmissionLower.PriceKernel7114
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
namespace Iris71.Certificate
def digit(bits packet i:Nat):Nat:=
 Nat.land (Nat.shiftRight packet (Nat.mul i bits)) (Nat.sub (Nat.shiftLeft 1 bits) 1)
theorem digit_eq : digit=entry:=by
 funext b x i
 change (x >>> (i*b)) &&& ((1 <<< b)-1)=(x >>> (i*b))%(1 <<< b)
 rw[Nat.shiftLeft_eq,Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod]
end Iris71.Certificate
namespace PathBits18
open Iris71.Certificate
private def bitsAt(x i w:Nat):Nat:=
 Nat.land (Nat.shiftRight x i) (Nat.sub (Nat.shiftLeft 1 w) 1)
private theorem bitsAt_eq(x i w:Nat):bitsAt x i w=(x >>> i)%(1 <<< w):=by
 change (x >>> i) &&& ((1 <<< w)-1)=(x >>> i)%(1 <<< w)
 rw[Nat.shiftLeft_eq,Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod]
def read(bits packet i:Nat):Nat:=digit bits packet i
private def pop64(x:Nat):Nat:=
 let a:=x-((x >>> 1) &&& 0x5555555555555555)
 let b:=(a &&& 0x3333333333333333)+((a >>> 2) &&& 0x3333333333333333)
 let c:=(b+(b >>> 4)) &&& 0x0f0f0f0f0f0f0f0f
 ((c*0x0101010101010101) >>> 56)%256
def atIndex(n default slope offset down width reg flags ranks data i:Nat):Nat:=
 if i<n then
  let block:=i/64
  let j:=i%64
  let mask:=read 64 flags block
  if mask.testBit j then
   let rank:=read reg ranks block+pop64 (mask%(1 <<< j))
   slope*i+offset+read width data rank-down
  else default
 else 0
def tagIndex(n width reg tags ranks data:Nat)(a b c:Nat→Nat)(i:Nat):Nat:=
 if i<n then
  let group:=i/32
  let j:=i%32
  let bits:=read 64 tags group
  let tag:=read 2 bits j
  if tag=0 then a i else if tag=1 then b i else if tag=2 then c i else
   let extras:=(bits &&& (bits >>> 1)) &&& 0x5555555555555555
   let rank:=read reg ranks group+pop64 (extras%(1 <<< (2*j)))
   read width data rank
 else 0
def flagIndex (n default slope offset down flags i : Nat) : Nat :=
  if i<n then
    if flags.testBit i then slope*i+offset-down else default
  else 0
def runIndex (n width reg flags ranks data i : Nat) : Nat :=
  if i<n then
    let block := i/64
    let j := i%64
    let mask := read 64 flags block
    let rank := read reg ranks block+pop64 (mask % (1 <<< (j+1)))
    read width data (rank-1)
  else 0
def packed(n block ob rb pb sb tb header data i:Nat):Nat:=
 if i<n then
  let h:=read (ob+rb+pb+sb+tb) header (i/block)
  let r:=read rb (h >>> ob) 0
  let j:=i%block
  let y:=bitsAt data ((h%(1 <<< ob))+j*r) r
  let v:=read pb (h >>> (ob+rb)) 0
  if sb=0 then v+y else
   let s:=read sb (h >>> (ob+rb+pb)) 0
   let t:=read tb (h >>> (ob+rb+pb+sb)) 0
   let gain:=y+(if v%2=0 then v/2 else 0) +
    (if s%2=0 then s/2*j else 0) +
    (if t%2=0 then t/2*(j*(j-1)/2) else 0)
   let loss:=(if v%2=1 then v/2 else 0) +
    (if s%2=1 then s/2*j else 0) +
    (if t%2=1 then t/2*(j*(j-1)/2) else 0)
   gain-loss
 else 0
def rows(n block ob rb pb sb tb header data:Nat):List Nat:=
 (List.range n).map (packed n block ob rb pb sb tb header data)

def dense(n block ob rb pb header data i:Nat):Nat:=
 bif Nat.blt i n then
  let h:=digit (Nat.add (Nat.add ob rb) pb) header (Nat.div i block)
  let r:=bitsAt h ob rb
  let y:=bitsAt data (Nat.add (Nat.land h (Nat.sub (Nat.shiftLeft 1 ob) 1)) (Nat.mul (Nat.mod i block) r)) r
  Nat.add (bitsAt h (Nat.add ob rb) pb) y
 else 0
theorem dense_eq(n block ob rb pb header data i:Nat):
 dense n block ob rb pb header data i=packed n block ob rb pb 0 0 header data i:=by
 have E(x:Nat):Nat.land x (Nat.sub (Nat.shiftLeft 1 ob) 1)=x%(1 <<< ob):=by
  change x &&& ((1 <<< ob)-1)=x%(1 <<< ob)
  rw[Nat.shiftLeft_eq,Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod]
 simp only [dense,packed,Bool.cond_eq_ite,Nat.blt_eq,E,bitsAt_eq,read,digit_eq,if_true,entry,Nat.zero_mul,Nat.add_zero,Nat.shiftRight_zero] <;> rfl
end PathBits18
