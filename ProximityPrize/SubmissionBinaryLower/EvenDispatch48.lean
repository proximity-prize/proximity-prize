import ProximityPrize.SubmissionBinaryLower.G51LocalEven
import ProximityPrize.SubmissionBinaryLower.G51EvenCharge
import ProximityPrize.SubmissionBinaryLower.EvenCollection49
import ProximityPrize.SubmissionBinaryLower.EvenCommon49
import ProximityPrize.SubmissionBinaryLower.EvenPlus128Lower49
import ProximityPrize.SubmissionBinaryLower.EvenPlus128Upper49
import ProximityPrize.SubmissionBinaryLower.EvenPlus128Big49
import ProximityPrize.SubmissionBinaryLower.EvenShape48
import ProximityPrize.SubmissionBinaryLower.EvenPay128Lower48
import ProximityPrize.SubmissionBinaryLower.EvenPay128Upper48
import ProximityPrize.SubmissionBinaryLower.EvenPay128Mid48
import ProximityPrize.SubmissionBinaryLower.EvenPay128Big48
import ProximityPrize.SubmissionBinaryLower.EvenPay256One48
import ProximityPrize.SubmissionBinaryLower.EvenPay256Five48
import ProximityPrize.SubmissionBinaryLower.EvenPay512One48
import ProximityPrize.SubmissionBinaryLower.EvenPay512Big48
import ProximityPrize.SubmissionBinaryLower.EvenPay1024One48
import ProximityPrize.SubmissionBinaryLower.EvenPay1024Big48
import ProximityPrize.SubmissionBinaryLower.EvenPay2048Big48
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open BetaKernel.Table B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 6200

theorem ticket_rows49 {P d y m:ℤ} {x:ℕ→ℚ} {z db dt back:ℚ}
    (level:P=128∨P=256∨P=512∨P=1024∨2048≤ P)
    (fl:2*P+4*d≤ y) (dy:(d:ℚ)=qDegree x-524288) (yy:(y:ℚ)=yDegree x)
    (caps:B6444Jet.Caps48 P d y m) (mp:P%3≠0) (my:m≤ y) (fees:Ticket50 P db dt x z m back)
    (dv:2048≤P→2048∣P):
    ChargeEven51 x z db dt back:=by
  have price:=fees.old
  have pp:128≤ P:=by omega
  have basic:=price 10 2 12 4 3 1 4 0 1 0 (by decide) (by decide) (by decide) (by decide) (fun st=>by
    simp only [zero_mul,add_zero,one_mul];exact (AstraLog6430.evenCommon49 pp mp st).1)
  have help:=price 8 6 9 4 3 0 4 0 1 5 (by decide) (by decide) (by decide) (by decide) (fun st=>by
    simp only [zero_mul,add_zero,sub_zero,one_mul];exact (AstraLog6430.evenCommon49 pp mp st).2)
  have ym:(m:ℚ)≤ yDegree x:=by rw [←yy];exact_mod_cast my
  have p1 (h:P=128):=fees 5658 0 6329 2507 2000 3367 2570 2 652 112 27 (by decide) (by decide) (by decide) (by decide) (by decide) (fun st nn rb=>AstraLog6430.evenRate51_1 h st nn rb)
  have p2 (h:P=128):=fees 5473 0 9006 2553 2000 3327 2613 102 675 3148 19 (by decide) (by decide) (by decide) (by decide) (by decide) (fun st nn rb=>AstraLog6430.evenRate51_2 h st nn rb)
  have p3 (h:P=128):=fees 7974 3686 4638 3957 3000 2065 4017 1 1077 6994 58 (by decide) (by decide) (by decide) (by decide) (by decide) (fun st nn rb=>AstraLog6430.evenRate51_3 h st nn rb)
  have p4 (h:P=256):=fees 5097 95 8514 2507 2000 3327 2590 0 676 2474 26 (by decide) (by decide) (by decide) (by decide) (by decide) (fun st nn rb=>AstraLog6430.evenRate51_4 h st nn rb)
  have p5 (h:P=512):=fees 8543 3009 5630 2525 2000 3329 2598 0 674 1906 23 (by decide) (by decide) (by decide) (by decide) (by decide) (fun st nn rb=>AstraLog6430.evenRate51_5 h st nn rb)
  have p6 (h:P=1024):=fees 3340 145 (-2270) 1338 2000 3334 2002 0 668 1065 176 (by decide) (by decide) (by decide) (by decide) (by decide) (fun st nn rb=>AstraLog6430.evenRate51_6 h st nn rb)
  have p7 (h:2048≤P):=fees 3336 532 3868 1336 2000 3336 2000 0 666 532 171 (by decide) (by decide) (by decide) (by decide) (by decide) (fun st nn rb=>AstraLog6430.evenRate51_7 h (dv h) st nn rb)
  rcases level with h|h|h|h|h
  · rcases caps.level128_48 h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|a
    · have paid:=price 19330 9666 8900 4407 3003 3375 4267 605 1130 11889 (by decide) (by decide) (by decide) (by decide)
        (fun st=> AstraLog6430.pay128Lower48 h st)
      refine .s128Lower ?_  ?_  ?_ paid basic help (price 6266 4578 6011 2968 2034 2093 2875 284 753 7104 (by decide) (by decide) (by decide) (by decide) (fun st=> AstraLog6430.plus128Lower49 h st)) (p1 h) (p2 h) (p3 h)
      · have aux:256+4*d≤ y:=by omega
        rw [←dy,←yy]
        exact_mod_cast aux
      · have aux:y≤2048:=by omega
        rw [←yy]
        exact_mod_cast aux
      · have aux:5*m≤4100+y:=by omega
        rw [←yy]
        exact_mod_cast aux
    · have paid:=price 9671 4836 4447 2108 1597 2655 2122 262 547 2655 (by decide) (by decide) (by decide) (by decide)
        (fun st=> AstraLog6430.pay128Upper48 h st)
      refine .s128Upper ?_  ?_  ?_ paid basic help (price 5914 2663 3608 1712 1289 2145 1715 89 432 1896 (by decide) (by decide) (by decide) (by decide) (fun st=> AstraLog6430.plus128Upper49 h st)) (p1 h) (p2 h) (p3 h)
      · have aux:256+4*d≤ y:=by omega
        rw [←dy,←yy]
        exact_mod_cast aux
      · have aux:2304≤ y:=by omega
        rw [←yy]
        exact_mod_cast aux
      · have aux:5*m≤500+3*y:=by omega
        rw [←yy]
        exact_mod_cast aux
    · have paid:=price 51547 25776 23733 11231 8529 14183 11317 1615 2909 13743 (by decide) (by decide) (by decide) (by decide)
        (fun st=> AstraLog6430.pay128Mid48 h st)
      refine .s128Mid ?_  ?_  ?_ paid basic help (price 5914 2663 3608 1712 1289 2145 1715 89 432 1896 (by decide) (by decide) (by decide) (by decide) (fun st=> AstraLog6430.plus128Upper49 h st)) (p1 h) (p2 h) (p3 h)
      · have aux:256+4*d≤ y:=by omega
        rw [←dy,←yy]
        exact_mod_cast aux
      · have aux:3584≤ y:=by omega
        rw [←yy]
        exact_mod_cast aux
      · have aux:100*m≤43000+59*y:=by omega
        rw [←yy]
        exact_mod_cast aux
    · have paid:=price 1933 967 890 420 321 541 421 61 108 0 (by decide) (by decide) (by decide) (by decide)
        (fun st=> AstraLog6430.pay128Big48 h st)
      refine .s128Big ?_  ?_ paid basic help (price 1965 886 1202 569 432 726 568 30 142 0 (by decide) (by decide) (by decide) (by decide) (fun st=> AstraLog6430.plus128Big49 h st)) ym (p1 h) (p2 h) (p3 h)
      · have aux:256+4*d≤ y:=by omega
        rw [←dy,←yy]
        exact_mod_cast aux
      · have aux:4608≤ y:=by omega
        rw [←yy]
        exact_mod_cast aux
  · rcases caps.level256 h with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,c⟩|⟨a,b,c⟩|a
    · have paid:=price 1289 644 593 281 213 353 283 40 75 364 (by decide) (by decide) (by decide) (by decide)
        (fun st=> AstraLog6430.pay256One48 h st)
      refine .s256One ?_  ?_  ?_  ?_ paid basic help (p4 h)
      · have aux:512+4*d≤ y:=by omega
        rw [←dy,←yy]
        exact_mod_cast aux
      · have aux:y=512:=by omega
        rw [←yy]
        exact_mod_cast aux
      · have aux:d=0:=by omega
        rw [←dy]
        exact_mod_cast aux
      · have aux:m≤1:=by omega
        exact_mod_cast aux
    · have paid:=price 1289 644 593 281 213 353 283 40 75 364 (by decide) (by decide) (by decide) (by decide)
        (fun st=> AstraLog6430.pay256One48 h st)
      refine .s256Two ?_  ?_  ?_  ?_ paid basic help (p4 h)
      · have aux:512+4*d≤ y:=by omega
        rw [←dy,←yy]
        exact_mod_cast aux
      · have aux:y=1024:=by omega
        rw [←yy]
        exact_mod_cast aux
      · have aux:d=0:=by omega
        rw [←dy]
        exact_mod_cast aux
      · have aux:m≤128:=by omega
        exact_mod_cast aux
    · have paid:=price 1289 644 593 281 213 353 283 40 75 364 (by decide) (by decide) (by decide) (by decide)
        (fun st=> AstraLog6430.pay256One48 h st)
      refine .s256Three ?_  ?_  ?_  ?_ paid basic help (p4 h)
      · have aux:512+4*d≤ y:=by omega
        rw [←dy,←yy]
        exact_mod_cast aux
      · have aux:y=1536:=by omega
        rw [←yy]
        exact_mod_cast aux
      · have aux:d=256:=by omega
        rw [←dy]
        exact_mod_cast aux
      · have aux:m≤480:=by omega
        exact_mod_cast aux
    · have paid:=price 1289 644 593 281 213 353 283 40 75 364 (by decide) (by decide) (by decide) (by decide)
        (fun st=> AstraLog6430.pay256One48 h st)
      refine .s256Four ?_  ?_  ?_ paid basic help (p4 h)
      · have aux:512+4*d≤ y:=by omega
        rw [←dy,←yy]
        exact_mod_cast aux
      · have aux:y=2048:=by omega
        rw [←yy]
        exact_mod_cast aux
      · have aux:m≤880:=by omega
        exact_mod_cast aux
    · have paid:=price 4514 2256 2075 983 747 1247 987 121 252 0 (by decide) (by decide) (by decide) (by decide)
        (fun st=> AstraLog6430.pay256Five48 h st)
      refine .s256Five ?_  ?_  ?_  ?_ paid basic help (p4 h)
      · have aux:512+4*d≤ y:=by omega
        rw [←dy,←yy]
        exact_mod_cast aux
      · have aux:y=2560:=by omega
        rw [←yy]
        exact_mod_cast aux
      · have aux:d=512:=by omega
        rw [←dy]
        exact_mod_cast aux
      · have aux:m≤1600:=by omega
        exact_mod_cast aux
    · have paid:=price 4514 2256 2075 983 747 1247 987 121 252 0 (by decide) (by decide) (by decide) (by decide)
        (fun st=> AstraLog6430.pay256Five48 h st)
      refine .s256Big ?_  ?_ paid basic help ym (p4 h)
      · have aux:512+4*d≤ y:=by omega
        rw [←dy,←yy]
        exact_mod_cast aux
      · have aux:3072≤ y:=by omega
        rw [←yy]
        exact_mod_cast aux
  · rcases caps.level512 h with ⟨a,b,c⟩|⟨a,b,c⟩|a
    · have paid:=price 1934 967 890 426 315 523 424 54 110 672 (by decide) (by decide) (by decide) (by decide)
        (fun st=> AstraLog6430.pay512One48 h st)
      refine .s512One ?_  ?_  ?_  ?_ paid basic help (p5 h)
      · have aux:1024+4*d≤ y:=by omega
        rw [←dy,←yy]
        exact_mod_cast aux
      · have aux:y=1024:=by omega
        rw [←yy]
        exact_mod_cast aux
      · have aux:d=0:=by omega
        rw [←dy]
        exact_mod_cast aux
      · have aux:m≤1:=by omega
        exact_mod_cast aux
    · have paid:=price 1934 967 890 426 315 523 424 54 110 672 (by decide) (by decide) (by decide) (by decide)
        (fun st=> AstraLog6430.pay512One48 h st)
      refine .s512Two ?_  ?_  ?_  ?_ paid basic help (p5 h)
      · have aux:1024+4*d≤ y:=by omega
        rw [←dy,←yy]
        exact_mod_cast aux
      · have aux:y=2048:=by omega
        rw [←yy]
        exact_mod_cast aux
      · have aux:d=0:=by omega
        rw [←dy]
        exact_mod_cast aux
      · have aux:m≤256:=by omega
        exact_mod_cast aux
    · have paid:=price 1933 967 890 425 316 527 423 61 109 0 (by decide) (by decide) (by decide) (by decide)
        (fun st=> AstraLog6430.pay512Big48 h st)
      refine .s512Big ?_  ?_ paid basic help ym (p5 h)
      · have aux:1024+4*d≤ y:=by omega
        rw [←dy,←yy]
        exact_mod_cast aux
      · have aux:3072≤ y:=by omega
        rw [←yy]
        exact_mod_cast aux
  · rcases caps.level1024 h with ⟨a,b,c⟩|a
    · have paid:=price 2579 1289 1186 564 424 705 565 71 145 705 (by decide) (by decide) (by decide) (by decide)
        (fun st=> AstraLog6430.pay1024One48 h st)
      refine .s1024One ?_  ?_  ?_  ?_ paid basic help (p6 h)
      · have aux:2048+4*d≤ y:=by omega
        rw [←dy,←yy]
        exact_mod_cast aux
      · have aux:y=2048:=by omega
        rw [←yy]
        exact_mod_cast aux
      · have aux:d=0:=by omega
        rw [←dy]
        exact_mod_cast aux
      · have aux:m≤1:=by omega
        exact_mod_cast aux
    · have paid:=price 1289 645 593 282 212 353 282 35 74 0 (by decide) (by decide) (by decide) (by decide)
        (fun st=> AstraLog6430.pay1024Big48 h st)
      refine .s1024Big ?_  ?_ paid basic help ym (p6 h)
      · have aux:2048+4*d≤ y:=by omega
        rw [←dy,←yy]
        exact_mod_cast aux
      · have aux:4096≤ y:=by omega
        rw [←yy]
        exact_mod_cast aux
  · have paid:=price 1295 647 590 283 212 353 282 0 74 0 (by decide) (by decide) (by decide) (by decide)
      (fun st=> AstraLog6430.pay2048Big48 h st)
    refine .s2048Big ?_ paid basic help ym (p7 h)
    · have aux:4096+4*d≤ y:=by omega
      rw [←dy,←yy]
      exact_mod_cast aux

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
