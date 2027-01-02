import ProximityPrize.SubmissionLower.UpperBid20
set_option linter.all false

set_option Elab.async false
namespace ahk.Certificate.a9e.a9c.aAy
open ahk.Dual
namespace gil.gik
def s9z(a:gik)(m:avX)(L:List Lot)(nXL:Scheme)(p:Part)
  (v y:Nat):Bool:=
 let w:=m.aEe p
 let d:=a.top m p
 decide (d<p.lo) || (a.a7W w p.lo d v y &&
  let q:=a.quote w p.lo d v y
  kRX.amB L nXL q.1 q.2)
def s9A(a:gik)(m:avX)(L:List Lot)(nXL:Scheme)(s:Script):
  Nat→ Part→Nat→Bool
 | 0,_,_=>false
 | n+1,p,i=>
  let c:=s.op i
  let t:=c%4
  if t=0 then a.s9z m L nXL p (c/4) (s.root i)
  else
   a.s9A m L nXL s n (a.child m p t false) (i+1) &&
   a.s9A m L nXL s n (a.child m p t true) (i+c/4)
theorem s9B(a:gik)(m:avX)(L:List Lot)(nXL:Scheme)(s:Script)
  (n:Nat)(p:Part)(i:Nat):
  a.s9A m L nXL s n p i=a.run m (kRX.score L nXL) s n p i:=by
 induction n generalizing p i with
 | zero=>rfl
 | succ n ih=>simp only[s9A,run,s9z,leaf,kRX.s9x,ih]
end gil.gik
namespace gil.Config
theorem sDt{c:Config}{m:avX}{L:List Lot}{nXL:Scheme}{s:Script}
  (h:(c.hO8 m.law s.kind).s9A m L nXL s 30 (initial m s) 0=true):
  c.fits m (kRX.score L nXL) s=true:=by
 simpa only[fits,gil.gik.s9B] using h
end gil.Config
namespace kRC
theorem sDt{m:avX}{L:List Lot}{nXL:Scheme}{s:Script}
  (h:(hO8 m.law).s9A m L nXL s 30 (initial m (2*unit)) 0=true):
  fits m (kRX.score L nXL) s=true:=by
 simpa only[fits,kRH,gil.gik.s9B] using h
end kRC
namespace kRF
theorem sDs{m:avX}{L:List Lot}{nXL:Scheme}{s:Script}
  {k lo:Nat}(h:(hO8 m.law k).s9A m L nXL s 30 (kRC.initial m lo) 0=true):
  kRH m (kRX.score L nXL) k s lo=true:=by
 simpa only[kRH,gil.gik.s9B] using h
theorem sDt{m:avX}{L:List Lot}{nXL:Scheme}{s:Script}
  {k:Nat}(h:(hO8 m.law k).s9A m L nXL s 30 (kRC.initial m (2*unit)) 0=true):
  fits m (kRX.score L nXL) k s=true:=
 sDs h
end kRF
namespace hEF
def s9A(m:avX)(L:List Lot)(nXL:Scheme)(s:Script):Nat→ Part→Nat→Bool
 | 0,_,_=>false
 | n+1,p,i=>
  let c:=s.op i
  if c%4=0 then kRX.amB L nXL (charge m p s.kind) (fun _=>0)
  else
   let j:=(p.i+p.j)/2
   s9A m L nXL s n {p with j:=j} (i+1) &&
   s9A m L nXL s n {p with i:=j} (i+c/4)
theorem s9B(m:avX)(L:List Lot)(nXL:Scheme)(s:Script)
  (n:Nat)(p:Part)(i:Nat):
  s9A m L nXL s n p i=run m (kRX.score L nXL) s n p i:=by
 induction n generalizing p i with
 | zero=>rfl
 | succ n ih=>simp only[s9A,run,kRX.s9x,ih]
theorem sDt{m:avX}{L:List Lot}{nXL:Scheme}{s:Script}
  (h:s9A m L nXL s 30 (m.hHU s) 0=true):
  fits m (kRX.score L nXL) s=true:=by
 simpa only[fits,s9B] using h
end hEF
end ahk.Certificate.a9e.a9c.aAy
