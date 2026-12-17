import ProximityPrize.SubmissionLower.Fro97Rank

/-! Compact table for the chosen projection. Only the sum of the
last two digits affects the triangular count. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
namespace Fro97
open Finset
def values : ℕ→ℕ
  | 0 => 62111964
  | 1 => 122845300
  | 2 => 182125510
  | 3 => 240037384
  | 4 => 296579962
  | 5 => 351808860
  | 6 => 405751406
  | 7 => 458397232
  | 8 => 509717170
  | 9 => 559766676
  | 10 => 608573014
  | 11 => 656135256
  | 12 => 594368295
  | 13 => 533924016
  | 14 => 474821960
  | 15 => 417034816
  | 16 => 360563448
  | 17 => 305352144
  | 18 => 251373480
  | 19 => 198637728
  | 20 => 147173960
  | 21 => 96926624
  | 22 => 47868360
  | _ => 0

private theorem h0:table (Fro95.generous 7949408) 0=values 0:=by decide +kernel
private theorem h1:table (Fro95.generous 7949408) 1=values 1:=by decide +kernel
private theorem h2:table (Fro95.generous 7949408) 2=values 2:=by decide +kernel
private theorem h3:table (Fro95.generous 7949408) 3=values 3:=by decide +kernel
private theorem h4:table (Fro95.generous 7949408) 4=values 4:=by decide +kernel
private theorem h5:table (Fro95.generous 7949408) 5=values 5:=by decide +kernel
private theorem h6:table (Fro95.generous 7949408) 6=values 6:=by decide +kernel
private theorem h7:table (Fro95.generous 7949408) 7=values 7:=by decide +kernel
private theorem h8:table (Fro95.generous 7949408) 8=values 8:=by decide +kernel
private theorem h9:table (Fro95.generous 7949408) 9=values 9:=by decide +kernel
private theorem h10:table (Fro95.generous 7949408) 10=values 10:=by decide +kernel
private theorem h11:table (Fro95.generous 7949408) 11=values 11:=by decide +kernel
private theorem h12:table (Fro95.generous 7949408) 12=values 12:=by decide +kernel
private theorem h13:table (Fro95.generous 7949408) 13=values 13:=by decide +kernel
private theorem h14:table (Fro95.generous 7949408) 14=values 14:=by decide +kernel
private theorem h15:table (Fro95.generous 7949408) 15=values 15:=by decide +kernel
private theorem h16:table (Fro95.generous 7949408) 16=values 16:=by decide +kernel
private theorem h17:table (Fro95.generous 7949408) 17=values 17:=by decide +kernel
private theorem h18:table (Fro95.generous 7949408) 18=values 18:=by decide +kernel
private theorem h19:table (Fro95.generous 7949408) 19=values 19:=by decide +kernel
private theorem h20:table (Fro95.generous 7949408) 20=values 20:=by decide +kernel
private theorem h21:table (Fro95.generous 7949408) 21=values 21:=by decide +kernel
private theorem h22:table (Fro95.generous 7949408) 22=values 22:=by decide +kernel

theorem tab (u:ℕ) (hu:u<23):table (Fro95.generous 7949408) u=values u:=by
  interval_cases u
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
  · exact h21
  · exact h22

theorem price (k:ℕ):sharp 7949408 (table (Fro95.generous 7949408)) k=sharp 7949408 values k:=by
  unfold sharp
  split
  · apply congrArg (fun x:ℕ=>x/(7949408^4))
    unfold charge
    rw [tally_sum,tally_sum]
    apply sum_congr rfl
    intro u hu
    rw [tab u (mem_range.mp hu)]
  rfl
end Fro97


