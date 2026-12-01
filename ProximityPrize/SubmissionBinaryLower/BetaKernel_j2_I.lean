import ProximityPrize.SubmissionBinaryLower.BetaKernel_j1_residue_2_all
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
namespace RowTable
local notation "n" => Form.node
local notation "z" => Form.zero
def r2604 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z) z)) z), .le⟩
def r2605 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z) z)) z)), .le⟩
def r2606 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z))) z) z), .le⟩
def r2607 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) z)))), .le⟩
def r2608 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)) z) z))), .le⟩
def r2609 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)))))) z), .le⟩
def r2610 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z) z) z))), .le⟩
def r2611 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z) z) z)), .le⟩
def r2612 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)) z)))), .le⟩
def r2613 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) z)) z) z), .le⟩
def r2614 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) z) z) z)), .le⟩
def r2615 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))) z)) z) z), .le⟩
def r2616 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z))))), .le⟩
def r2617 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))))) z)), .le⟩
def r2618 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)))) z) z), .le⟩
def r2619 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) z) z) z)), .le⟩
def r2620 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) z)) z) z), .le⟩
def r2621 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z)) z)), .le⟩
def r2622 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))))) z) z), .le⟩
def r2623 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z)) z) z)), .le⟩
def r2624 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z) z) z) z)), .le⟩
def r2625 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z)) z) z) z), .le⟩
def r2626 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z))) z)), .le⟩
def r2627 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z) z) z)), .le⟩
def r2628 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) z)) z) z), .le⟩
def r2629 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))) z))), .le⟩
def r2630 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z) z) z) z), .le⟩
def r2631 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)) z)) z) z), .le⟩
def r2632 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z)) z)), .le⟩
def r2633 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)))) z)), .le⟩
def r2634 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) z)) z)), .le⟩
def r2635 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z) z)) z), .le⟩
def r2636 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z))) z) z), .le⟩
def r2637 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z))) z)), .le⟩
def r2638 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)) z) z) z)), .le⟩
def r2639 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z)))), .le⟩
def r2640 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) z) z))), .le⟩
def r2641 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z)))), .le⟩
def r2642 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)))) z)) z), .le⟩
def r2643 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z) z))), .le⟩
def r2644 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))))) z))), .le⟩
def r2645 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z)) z) z)), .le⟩
def r2646 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z))) z) z) z), .le⟩
def r2647 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)))) z)) z), .le⟩
def r2648 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z))) z) z)), .le⟩
def r2649 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) z)) z)), .le⟩
def r2650 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) z) z) z)), .le⟩
def r2651 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)))) z))), .le⟩
def r2652 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z)) z)), .le⟩
def r2653 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z) z))), .le⟩
def r2654 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)) z) z))), .le⟩
def r2655 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)) z) z)) z), .le⟩
def r2656 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z)) z) z)), .le⟩
def r2657 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z) z)) z) z), .le⟩
def r2658 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z)) z))), .le⟩
def r2659 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z)) z)), .le⟩
def r2660 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) z) z))), .le⟩
def r2661 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z)) z) z)), .le⟩
def r2662 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z))) z) z), .le⟩
def r2663 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) z)) z) z), .le⟩
def r2664 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z)) z)) z), .le⟩
def r2665 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z)))) z), .le⟩
def r2666 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z))))) z), .le⟩
def r2667 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) z)))), .le⟩
def r2668 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))))) z)), .le⟩
def r2669 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z) z)))), .le⟩
def r2670 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z))))), .le⟩
def r2671 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z)))) z), .le⟩
def r2672 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z) z))) z), .le⟩
def r2673 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z) z)) z), .le⟩
def r2674 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z)) z))), .le⟩
def r2675 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))))))), .le⟩
def r2676 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z) z) z) z), .le⟩
def r2677 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z) z) z)) z), .le⟩
def r2678 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z) z) z) z), .le⟩
def r2679 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z)) z))), .le⟩
def r2680 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z))) z), .le⟩
def r2681 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z)) z))), .le⟩
def r2682 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))) z) z) z) z), .le⟩
def r2683 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z)) z)), .le⟩
def r2684 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z)) z) z)), .le⟩
def r2685 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z) z) z) z)), .le⟩
def r2686 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z)) z) z) z), .le⟩
def r2687 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) z) z)) z), .le⟩
def r2688 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))))) z), .le⟩
def r2689 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z))) z)), .le⟩
def r2690 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)))))), .le⟩
def r2691 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z))) z))), .le⟩
def r2692 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z)) z) z) z), .le⟩
def r2693 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z)) z) z), .le⟩
def r2694 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)) z) z)) z), .le⟩
def r2695 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z) z))), .le⟩
def r2696 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z)) z) z), .le⟩
def r2697 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z)) z)), .le⟩
def r2698 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z)))) z), .le⟩
def r2699 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))) z))) z), .le⟩
def r2700 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z)) z)) z), .le⟩
def r2701 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z)) z)) z), .le⟩
def r2702 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) z) z) z)), .le⟩
def r2703 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))))) z) z)), .le⟩
def r2704 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))))) z)), .le⟩
def r2705 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)))) z) z), .le⟩
def r2706 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))) z) z)) z), .le⟩
def r2707 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z)))), .le⟩
def r2708 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z))) z)), .le⟩
def r2709 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z))))), .le⟩
def r2710 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z))) z) z), .le⟩
def r2711 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z) z))), .le⟩
def r2712 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)))) z), .le⟩
def r2713 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) z)))), .le⟩
def r2714 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) z)) z)), .le⟩
def r2715 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z) z) z) z), .le⟩
def r2716 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z))) z), .le⟩
def r2717 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z))) z))), .le⟩
def r2718 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z))))) z), .le⟩
def r2719 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z)) z) z) z), .le⟩
def r2720 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))))) z) z), .le⟩
def r2721 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z) z) z) z), .le⟩
def r2722 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z)) z) z)), .le⟩
def r2723 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z) z) z)), .le⟩
def r2724 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z) z))), .le⟩
def r2725 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z) z) z)) z), .le⟩
def r2726 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z) z) z)), .le⟩
def r2727 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z))) z))), .le⟩
def r2728 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)) z)) z)), .le⟩
def r2729 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z)) z) z)), .le⟩
def r2730 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) z) z))), .le⟩
def r2731 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z))) z)), .le⟩
def r2732 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z)))), .le⟩
def r2733 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)))) z) z), .le⟩
def r2734 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z)) z) z)), .le⟩
def r2735 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z)) z) z)), .le⟩
def r2736 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))))))), .le⟩
def r2737 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z) z)) z), .le⟩
def r2738 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z) z) z)), .le⟩
def r2739 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z)))) z), .le⟩
def r2740 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)))) z)), .le⟩
def r2741 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z))) z) z), .le⟩
def r2742 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z))) z)), .le⟩
def r2743 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z) z))), .le⟩
def r2744 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))) z) z) z), .le⟩
def r2745 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z)) z) z), .le⟩
def r2746 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)))) z))), .le⟩
def r2747 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))))) z))), .le⟩
def r2748 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z) z) z)), .le⟩
def r2749 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z)) z)), .le⟩
def r2750 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))) z) z))), .le⟩
def r2751 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z)))), .le⟩
def r2752 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z))) z)), .le⟩
def r2753 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z)) z) z) z), .le⟩
def r2754 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z) z) z) z) z), .le⟩
def r2755 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z))) z)) z), .le⟩
def r2756 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z))) z)), .le⟩
def r2757 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z)))), .le⟩
def r2758 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z)))) z), .le⟩
def r2759 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)))))), .le⟩
def r2760 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z) z) z)), .le⟩
def r2761 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z))) z))), .le⟩
def r2762 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z))) z) z)), .le⟩
def r2763 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z)))) z), .le⟩
def r2764 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z))) z)) z), .le⟩
def r2765 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) z) z))), .le⟩
def r2766 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z))) z), .le⟩
def r2767 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)))) z))), .le⟩
def r2768 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z)))), .le⟩
def r2769 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))) z) z) z)), .le⟩
def r2770 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z) z) z)) z), .le⟩
def r2771 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z)))), .le⟩
def r2772 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z))))), .le⟩
def r2773 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z) z) z) z), .le⟩
def r2774 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))))) z) z), .le⟩
def r2775 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z))) z)) z), .le⟩
def r2776 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)) z) z))), .le⟩
def r2777 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z) z))), .le⟩
def r2778 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z)))) z), .le⟩
def r2779 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z) z))), .le⟩
def r2780 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z)) z) z) z), .le⟩
def r2781 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)) z)) z), .le⟩
def r2782 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z))) z))), .le⟩
def r2783 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z))) z), .le⟩
def r2784 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))))) z) z), .le⟩
def r2785 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) z) z) z)), .le⟩
def r2786 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)))))) z), .le⟩
def r2787 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z)) z)), .le⟩
def r2788 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) z)) z)), .le⟩
def r2789 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z))) z) z), .le⟩
def r2790 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z))) z) z)), .le⟩
def r2791 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))))) z)), .le⟩
def r2792 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z) z))) z), .le⟩
def r2793 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z))) z)), .le⟩
def r2794 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)) z) z) z)), .le⟩
def r2795 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z))) z), .le⟩
def r2796 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))) z)))), .le⟩
def r2797 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z)) z))), .le⟩
def r2798 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z)) z)) z), .le⟩
def r2799 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z) z) z)), .le⟩
def r2800 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z))) z), .le⟩
def r2801 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z) z) z) z) z), .le⟩
def r2802 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z))) z)), .le⟩
def r2803 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))) z)) z)), .le⟩
def r2804 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z))) z) z)), .le⟩
def r2805 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z)) z))), .le⟩
def r2806 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)) z)) z) z), .le⟩
def r2807 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))))))), .le⟩
def r2808 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)))) z) z)), .le⟩
def r2809 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z)))), .le⟩
def r2810 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z) z)) z) z), .le⟩
def r2811 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)))))), .le⟩
def r2812 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z) z) z) z), .le⟩
def r2813 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z))) z) z)), .le⟩
def r2814 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) z)) z)), .le⟩
def r2815 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z) z))), .le⟩
def r2816 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) z)))), .le⟩
def r2817 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)) z))), .le⟩
def r2818 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))))) z)) z), .le⟩
def r2819 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z)) z))), .le⟩
def r2820 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)))) z) z) z), .le⟩
def r2821 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z))) z))), .le⟩
def r2822 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z) z))), .le⟩
def r2823 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z))))) z), .le⟩
def r2824 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z)) z))), .le⟩
def r2825 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z))) z), .le⟩
def r2826 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))) z) z)), .le⟩
def r2827 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z)))), .le⟩
def r2828 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z))) z) z), .le⟩
def r2829 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z) z) z) z), .le⟩
def r2830 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))) z) z) z) z), .le⟩
def r2831 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)))) z) z)), .le⟩
def r2832 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)) z)))), .le⟩
def r2833 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z)) z)) z), .le⟩
def r2834 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z)))), .le⟩
def r2835 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)))) z) z) z), .le⟩
def r2836 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z))) z) z)), .le⟩
def r2837 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z)) z)), .le⟩
def r2838 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z))) z)), .le⟩
def r2839 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z))))), .le⟩
def r2840 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z))))) z), .le⟩
def r2841 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z)))) z), .le⟩
def r2842 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z) z) z) z), .le⟩
def r2843 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z)) z)) z), .le⟩
def r2844 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z))) z), .le⟩
def r2845 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z))))), .le⟩
def r2846 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z) z))), .le⟩
def r2847 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z)) z) z)), .le⟩
def r2848 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)))) z) z)), .le⟩
def r2849 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z) z)) z), .le⟩
def r2850 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z)))), .le⟩
def r2851 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z)) z) z), .le⟩
def r2852 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z)) z) z) z), .le⟩
def r2853 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z)) z) z)), .le⟩
def r2854 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)) z) z)), .le⟩
def r2855 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))) z))) z), .le⟩
def r2856 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)))) z)), .le⟩
def r2857 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z))) z)), .le⟩
def r2858 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z))))), .le⟩
def r2859 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z) z)) z), .le⟩
def r2860 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) z) z)) z), .le⟩
def r2861 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))) z) z) z)), .le⟩
def r2862 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))))) z) z), .le⟩
def r2863 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)))))), .le⟩
def r2864 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z)) z)) z), .le⟩
def r2865 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)) z) z) z), .le⟩
def r2866 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) z) z)) z), .le⟩
def r2867 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) z)))), .le⟩
def r2868 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))))))), .le⟩
def r2869 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)))) z)), .le⟩
def r2870 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)))))), .le⟩
def r2871 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z) z)) z) z), .le⟩
def r2872 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z) z) z)), .le⟩
def r2873 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z) z)))), .le⟩
def r2874 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z) z) z) z), .le⟩
def r2875 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z))))) z), .le⟩
def r2876 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z)) z) z) z), .le⟩
def r2877 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z) z))), .le⟩
def r2878 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z))) z) z) z), .le⟩
def r2879 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)))) z) z), .le⟩
def r2880 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)))) z)) z), .le⟩
def r2881 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))))) z)), .le⟩
def r2882 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z)) z) z), .le⟩
def r2883 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z))) z) z), .le⟩
def r2884 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z) z)) z)), .le⟩
def r2885 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z))) z), .le⟩
def r2886 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z))) z), .le⟩
def r2887 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z) z) z) z), .le⟩
def r2888 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z) z) z)), .le⟩
def r2889 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z))) z) z) z), .le⟩
def r2890 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)))) z)), .le⟩
def r2891 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z)))) z), .le⟩
def r2892 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)))) z)), .le⟩
def r2893 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z)) z))), .le⟩
def r2894 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)))))), .le⟩
def r2895 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z) z)) z), .le⟩
def r2896 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z)) z))), .le⟩
def r2897 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)) z)) z)), .le⟩
def r2898 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) z) z)) z), .le⟩
def r2899 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z)) z)), .le⟩
def r2900 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z)) z) z), .le⟩
def r2901 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)))) z)), .le⟩
def r2902 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z) z) z)), .le⟩
def r2903 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))) z) z) z) z), .le⟩
def r2904 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z))))), .le⟩
def r2905 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) z) z))), .le⟩
def r2906 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z)) z) z) z), .le⟩
def r2907 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z)))), .le⟩
def r2908 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z)) z)) z), .le⟩
def r2909 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z))))), .le⟩
def r2910 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z))))), .le⟩
def r2911 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z))) z) z) z), .le⟩
def r2912 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z) z) z)), .le⟩
def r2913 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z)) z)), .le⟩
def r2914 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z)))), .le⟩
def r2915 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))))))), .le⟩
def r2916 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z)) z) z), .le⟩
def r2917 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z))) z), .le⟩
def r2918 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z)))), .le⟩
def r2919 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z) z) z))), .le⟩
def r2920 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))) z) z)) z), .le⟩
def r2921 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z))))), .le⟩
def r2922 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z))) z) z) z), .le⟩
def r2923 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z))))), .le⟩
def r2924 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z))) z)), .le⟩
def r2925 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)) z)) z) z), .le⟩
def r2926 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z) z) z) z), .le⟩
def r2927 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z))) z)) z), .le⟩
def r2928 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z)) z)), .le⟩
def r2929 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z))) z), .le⟩
def r2930 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z))) z) z)), .le⟩
def r2931 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z))))), .eq⟩
def r2932 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) (n 0 z (n 0 z (n 0 (n 25 z z) z))))), .le⟩
def r2933 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z))), .le⟩
def r2934 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z))), .le⟩
def r2935 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) (n 0 (n 0 (n 0 z (n 5 z z)) z) (n 0 z (n 0 (n (-8) z z) z)))) (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)), .le⟩
def r2936 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) (n 0 z (n 0 (n 2 z z) z)))) (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))), .le⟩
def r2937 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z)), .eq⟩
def r2938 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) (n 0 (n 0 z (n 7 z z)) z)) z)), .le⟩
def r2939 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z)), .le⟩
def r2940 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) (n 0 z (n 0 (n 0 z (n (-2) z z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n (-4) z z))) z) z)), .le⟩
def r2941 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 5 z z))) (n 0 (n 0 z (n (-8) z z)) z)) (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))), .le⟩
def r2942 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) (n 0 (n 0 z (n 2 z z)) z)) z) (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)), .le⟩
def r2943 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 8 z z))) z))), .le⟩
def r2944 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z)))))), .le⟩
def r2945 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) (n 0 z (n 0 z (n 0 z (n 1 z z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n (-4) z z)))))), .le⟩
def r2946 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) (n 0 (n 0 z (n 0 z (n (-8) z z))) (n 0 z (n 0 z (n 5 z z))))) (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)), .le⟩
def r2947 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 2 z z))) (n 0 z (n 0 z (n (-1) z z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))), .le⟩
def r2948 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z) z)), .eq⟩
def r2949 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 25 z z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))), .le⟩
def r2950 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z)), .le⟩
def r2951 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z)), .le⟩
def r2952 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) (n 0 (n 0 (n 0 (n 5 z z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))), .le⟩
def r2953 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 8 z z) z) z) z) (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z))), .le⟩
def r2954 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)))), .eq⟩
def r2955 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) (n 0 (n 0 (n 0 (n 7 z z) z) z) z)))), .le⟩
def r2956 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z))), .le⟩
def r2957 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z))), .le⟩
def r2958 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) (n 0 (n 0 (n 0 (n (-8) z z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)), .le⟩
def r2959 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) (n 0 (n 0 (n 0 (n 8 z z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z))), .le⟩
def r2960 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 8 z z) z) z))) z)), .le⟩
def r2961 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z)), .le⟩
def r2962 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z) z)), .le⟩
def r2963 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 5 z z) z)) z) (n 0 z (n 0 (n 0 (n (-8) z z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))), .le⟩
def r2964 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) (n 0 z (n 0 (n 0 (n 8 z z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))), .le⟩
def r2965 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z))), .eq⟩
def r2966 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 25 z z) z)) z) z))), .le⟩
def r2967 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)))), .le⟩
def r2968 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z)))), .le⟩
def r2969 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n (-8) z z) z)) z) (n 0 (n 0 z (n 0 (n 5 z z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)), .le⟩
def r2970 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 8 z z) z)) z) z)) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z)))), .le⟩
def r2971 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z) z)), .eq⟩
def r2972 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 7 z z) z))) (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)), .le⟩
def r2973 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) z)), .le⟩
def r2974 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))) z)), .le⟩
def r2975 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-8) z z) z))) (n 0 z (n 0 z (n 0 (n 5 z z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))), .le⟩
def r2976 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 8 z z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))) z)), .le⟩
def r2977 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 8 z z) z)))))), .le⟩
def r2978 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z))), .le⟩
def r2979 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z))), .le⟩
def r2980 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 5 z z)) z) z) (n 0 z (n 0 z (n 0 (n (-8) z z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)), .le⟩
def r2981 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 8 z z) z))))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z))), .le⟩
def r2982 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 13 z z) z) z) z) z)))), .le⟩
def r2983 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-7) z z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 20 z z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-3) z z) z) z) z) z)))), .le⟩
def r2984 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)))), .eq⟩
def r2985 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 25 z z) z)) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z)), .le⟩
def r2986 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)) z))), .le⟩
def r2987 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)) z), .le⟩
def r2988 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 8 z z) z)) z) z)))), .le⟩
def r2989 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) z)), .eq⟩
def r2990 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 7 z z) z)) z))) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z)), .le⟩
def r2991 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z) z) z)), .le⟩
def r2992 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z) z) z) z), .le⟩
def r2993 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 8 z z) z)) z))) z)), .le⟩
def r2994 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 8 z z) z))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z))), .le⟩
def r2995 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z)))), .le⟩
def r2996 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z))) z), .le⟩
def r2997 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 8 z z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z)))), .le⟩
def r2998 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z) z)), .eq⟩
def r2999 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 25 z z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z))), .le⟩
def r3000 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z))))) z)), .le⟩
def r3001 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 6 z z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 5 z z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-8) z z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z))), .le⟩
def r3002 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z))))) z)), .le⟩
def r3003 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z)), .le⟩
def r3004 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 3 z z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 4 z z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)) z), .le⟩
def r3005 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z))), .le⟩
def r3006 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-8) z z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z))), .le⟩
def r3007 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z))))))), .eq⟩
def r3008 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 7 z z) z)))))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z))), .le⟩
def r3009 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z) z))), .le⟩
def r3010 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 5 z z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 6 z z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-8) z z) z))))))), .le⟩
def r3011 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z) z))), .le⟩
def r3012 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z))))))), .le⟩
def r3013 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 4 z z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 3 z z) z)))))) z), .le⟩
def r3014 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z)), .le⟩
def r3015 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-8) z z)) z) z) z) z))), .le⟩
def r3016 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 8 z z)) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z)), .le⟩
def r3017 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)) z) z)), .le⟩
def r3018 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 5 z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 6 z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-8) z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)))), .le⟩
def r3019 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z)) z) z)), .le⟩
def r3020 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z)) z)), .le⟩
def r3021 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 4 z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 3 z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z))) z), .le⟩
def r3022 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z)) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)))), .le⟩
def r3023 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-8) z z)) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)))), .le⟩
def r3024 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z))), .eq⟩
def r3025 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 25 z z)) z) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z)), .le⟩
def r3026 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z))))), .le⟩
def r3027 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 6 z z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 5 z z)) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-8) z z)) z) z)) z))), .le⟩
def r3028 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z))))), .le⟩
def r3029 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))))), .le⟩
def r3030 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 3 z z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 4 z z)) z) z)))) z), .le⟩
def r3031 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z)), .le⟩
def r3032 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 8 z z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z))))), .le⟩
def r3033 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z) z)), .eq⟩
def r3034 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 7 z z)) z)) z) z) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z)), .le⟩
def r3035 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 6 z z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 5 z z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-8) z z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z))), .le⟩
def r3036 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z)) z)), .le⟩
def r3037 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z)), .le⟩
def r3038 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 3 z z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 4 z z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z)) z), .le⟩
def r3039 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z))), .le⟩
def r3040 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 8 z z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z)) z)), .le⟩
def r3041 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 8 z z)) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)))), .le⟩
def r3042 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 5 z z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 6 z z)) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-8) z z)) z)) z)))), .le⟩
def r3043 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))) z))), .le⟩
def r3044 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 4 z z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 3 z z)) z)) z))) z), .le⟩
def r3045 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) z)), .le⟩
def r3046 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 8 z z)) z)) z)))), .le⟩
def r3047 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z)))) z)), .eq⟩
def r3048 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 25 z z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))))), .le⟩
def r3049 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 5 z z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 6 z z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-8) z z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))))), .le⟩
def r3050 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-4) z z))) z) z) z) z)), .le⟩
def r3051 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 4 z z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 3 z z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))))) z), .le⟩
def r3052 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 2 z z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z)))) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))))), .le⟩
def r3053 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 2 z z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 3 z z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 4 z z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n (-8) z z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))))), .eq⟩
def r3054 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-4) z z))) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z))), .eq⟩
def r3055 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 7 z z))) z) z) z)) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)))), .le⟩
def r3056 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 6 z z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 5 z z))) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-8) z z))) z) z) z))), .le⟩
def r3057 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-4) z z))) z) z)))), .le⟩
def r3058 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 3 z z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 4 z z))) z) z))) z), .le⟩
def r3059 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 2 z z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 2 z z))) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)) z)), .le⟩
def r3060 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 3 z z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 2 z z))) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-8) z z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 4 z z))) z) z)))), .eq⟩
def r3061 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 8 z z))) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z) z)), .le⟩
def r3062 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 6 z z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 5 z z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-8) z z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z))), .le⟩
def r3063 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-2) z z))) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-4) z z))) z))) z)), .le⟩
def r3064 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 3 z z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 4 z z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z)) z), .le⟩
def r3065 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 2 z z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 2 z z))) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z))), .le⟩
def r3066 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 3 z z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 2 z z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-8) z z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 4 z z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z))), .eq⟩
def r3067 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-4) z z))) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z))))), .eq⟩
def r3068 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 25 z z))) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z) z)), .le⟩
def r3069 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 5 z z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 6 z z))) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-8) z z))) z))))), .le⟩
def r3070 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z) z))), .le⟩
def r3071 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 2 z z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z) z) z)), .eq⟩
def r3072 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 2 z z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 2 z z))) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-8) z z)))) z) z))), .le⟩
def r3073 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z)) z)), .eq⟩
def r3074 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 7 z z)))) z)) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z)), .le⟩
def r3075 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 5 z z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 6 z z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-8) z z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)))), .le⟩
def r3076 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-4) z z))))) z) z)), .le⟩
def r3077 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z)))), .eq⟩
def r3078 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 2 z z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-8) z z))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)))), .le⟩
def r3079 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 8 z z))))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z))), .le⟩
def r3080 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 6 z z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 5 z z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-8) z z))))) z))), .le⟩
def r3081 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-4) z z)))))))), .le⟩
def r3082 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))))), .le⟩
def r3083 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z)))))) z)), .eq⟩
def r3084 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-8) z z)))))))), .le⟩
def r3085 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z) z) z)), .eq⟩
def r3086 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 25 z z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z))), .le⟩
def r3087 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 6 z z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 5 z z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z))), .le⟩
def r3088 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z) z)) z)), .le⟩
def r3089 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z)), .le⟩
def r3090 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z) z))), .eq⟩
def r3091 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 8 z z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z) z)) z)), .le⟩
def r3092 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z)))), .eq⟩
def r3093 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 7 z z) z) z) z) z) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z))), .le⟩
def r3094 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 5 z z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 6 z z) z) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z) z)))), .le⟩
def r3095 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z)) z))), .le⟩
def r3096 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z)))), .le⟩
def r3097 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) z) z)), .eq⟩
def r3098 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 8 z z) z) z) z) z) z)))), .le⟩
def r3099 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 8 z z) z) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z)), .le⟩
def r3100 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 5 z z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 6 z z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))))), .le⟩
def r3101 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z) z) z)), .le⟩
def r3102 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z))) z)), .le⟩
def r3103 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z))))), .eq⟩
def r3104 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 8 z z) z) z) z) z))) z)), .le⟩
def r3105 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) z))), .eq⟩
def r3106 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 25 z z) z) z) z)) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)) z)), .le⟩
def r3107 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 6 z z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 5 z z) z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z)) z) z))), .le⟩
def r3108 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z)))), .le⟩
def r3109 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)))), .le⟩
def r3110 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z)) z)), .eq⟩
def r3111 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 3 z z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 4 z z) z) z) z)) z)))), .eq⟩
def r3112 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) z) z)), .eq⟩
def r3113 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 7 z z) z) z) z))) z) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z)), .le⟩
def r3114 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 6 z z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 5 z z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z))), .le⟩
def r3115 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)))) z)), .le⟩
def r3116 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z)), .le⟩
def r3117 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) z))), .eq⟩
def r3118 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 3 z z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 4 z z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z))), .eq⟩
def r3119 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 8 z z) z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))))), .le⟩
def r3120 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 6 z z) z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z)))))), .le⟩
def r3121 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z) z))), .le⟩
def r3122 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)))))), .le⟩
def r3123 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) z) z)), .eq⟩
def r3124 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 3 z z) z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 4 z z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z)))))), .eq⟩
def r3125 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z)) z)), .eq⟩
def r3126 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 25 z z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)))), .le⟩
def r3127 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 6 z z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)))), .le⟩
def r3128 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z)) z) z)), .le⟩
def r3129 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z)) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z)) z)), .le⟩
def r3130 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 8 z z) z) z)) z) z)) z)), .le⟩
def r3131 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z)) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)))), .le⟩
def r3132 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)))), .le⟩
def r3133 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) z))), .eq⟩
def r3134 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 7 z z) z) z)) z)) z)) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))))), .le⟩
def r3135 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 6 z z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z)) z))), .le⟩
def r3136 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z))))), .le⟩
def r3137 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)))) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z))))), .le⟩
def r3138 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 8 z z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z))))), .le⟩
def r3139 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) z)), .le⟩
def r3140 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z))))), .le⟩
def r3141 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 8 z z) z) z))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z)), .le⟩
def r3142 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 6 z z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 5 z z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z))), .le⟩
def r3143 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z)) z)), .le⟩
def r3144 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z)) z)), .le⟩
def r3145 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 8 z z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z)) z)), .le⟩
def r3146 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z))), .le⟩
def r3147 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z))), .le⟩
def r3148 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z)))), .eq⟩
def r3149 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 25 z z) z) z))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) z)), .le⟩
def r3150 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 5 z z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 6 z z) z) z))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z))) z)))), .le⟩
def r3151 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z)))) z))), .le⟩
def r3152 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z)))), .le⟩
def r3153 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 8 z z) z) z))) z)))), .le⟩
def r3154 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) z)), .le⟩
def r3155 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))) z)), .eq⟩
def r3156 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 7 z z) z) z))))) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z)), .le⟩
def r3157 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 5 z z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 6 z z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))))), .le⟩
def r3158 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z) z) z) z)), .le⟩
def r3159 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))))) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))))) z)), .le⟩
def r3160 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 8 z z) z) z))))) z)), .le⟩
def r3161 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))))) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))))), .le⟩
def r3162 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 8 z z) z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z))), .le⟩
def r3163 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z)))), .le⟩
def r3164 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 6 z z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 5 z z) z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-8) z z) z)) z) z) z) z))), .le⟩
def r3165 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z) z)))), .le⟩
def r3166 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z)))), .le⟩
def r3167 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 8 z z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z) z)))), .le⟩
def r3168 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)) z)), .le⟩
def r3169 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) z) z)), .eq⟩
def r3170 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 25 z z) z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z))), .le⟩
def r3171 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z))) z)), .le⟩
def r3172 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 6 z z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 5 z z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-8) z z) z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z))), .le⟩
def r3173 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z))) z)), .le⟩
def r3174 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z))) z)), .le⟩
def r3175 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 8 z z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z))) z)), .le⟩
def r3176 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z))), .le⟩
def r3177 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 3 z z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-8) z z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 4 z z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z))), .eq⟩
def r3178 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z))))), .eq⟩
def r3179 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 7 z z) z)) z) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z))), .le⟩
def r3180 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)) z) z))), .le⟩
def r3181 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 5 z z) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 6 z z) z)) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-8) z z) z)) z) z))))), .le⟩
def r3182 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z)) z) z))), .le⟩
def r3183 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z))))), .le⟩
def r3184 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 8 z z) z)) z) z))))), .le⟩
def r3185 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z)), .le⟩
def r3186 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 3 z z) z)) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 4 z z) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-8) z z) z)) z) z))))), .eq⟩
def r3187 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 8 z z) z)) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z)), .le⟩
def r3188 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z))) z) z)), .le⟩
def r3189 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 5 z z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 6 z z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-8) z z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)))), .le⟩
def r3190 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z))) z) z)), .le⟩
def r3191 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z)) z)) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)) z)) z)), .le⟩
def r3192 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 8 z z) z)) z)) z)) z)), .le⟩
def r3193 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z)) z)) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)))), .le⟩
def r3194 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 3 z z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 4 z z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-8) z z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)))), .eq⟩
def r3195 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) z))), .eq⟩
def r3196 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 25 z z) z)) z))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))) z)), .le⟩
def r3197 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)))))), .le⟩
def r3198 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 6 z z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 5 z z) z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-8) z z) z)) z))) z))), .le⟩
def r3199 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z)))))), .le⟩
def r3200 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)))))), .le⟩
def r3201 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-3) z z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 8 z z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z)))))), .eq⟩
def r3202 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-8) z z) z)) z)))))), .le⟩
def r3203 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z) z) z) z)), .eq⟩
def r3204 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 7 z z) z))) z) z) z) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)) z)), .le⟩
def r3205 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z) z)) z)), .le⟩
def r3206 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 6 z z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 5 z z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-8) z z) z))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z))), .le⟩
def r3207 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z) z)) z)), .le⟩
def r3208 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z) z)) z)), .le⟩
def r3209 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-3) z z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 8 z z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z) z) z))), .eq⟩
def r3210 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-8) z z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z))), .le⟩
def r3211 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 8 z z) z))) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)))), .le⟩
def r3212 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z)) z))), .le⟩
def r3213 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 5 z z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 6 z z) z))) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-8) z z) z))) z) z)))), .le⟩
def r3214 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z)) z))), .le⟩
def r3215 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z) z)))), .le⟩
def r3216 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-3) z z) z))) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 8 z z) z))) z) z)))), .eq⟩
def r3217 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-8) z z) z))) z)) z))), .le⟩
def r3218 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z))) z)), .eq⟩
def r3219 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 25 z z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))))), .le⟩
def r3220 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) z) z) z)), .le⟩
def r3221 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 5 z z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 6 z z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-8) z z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))))), .le⟩
def r3222 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))) z) z) z)), .le⟩
def r3223 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z))) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z))) z)), .le⟩
def r3224 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-3) z z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 8 z z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z))))), .eq⟩
def r3225 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 8 z z) z))) z))) z)), .le⟩
def r3226 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z) z))), .eq⟩
def r3227 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 7 z z) z)))) z) z)) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)))), .le⟩
def r3228 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) z)))), .le⟩
def r3229 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 6 z z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 5 z z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-8) z z) z)))) z) z))), .le⟩
def r3230 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))) z)))), .le⟩
def r3231 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z))) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z)))), .le⟩
def r3232 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-3) z z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 8 z z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))) z)))), .eq⟩
def r3233 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 8 z z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))) z)))), .le⟩
def r3234 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 8 z z) z))))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z) z)), .le⟩
def r3235 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))))) z)), .le⟩
def r3236 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 6 z z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 5 z z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-8) z z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z))), .le⟩
def r3237 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z))))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))))) z)), .le⟩
def r3238 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))))) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))))) z)), .le⟩
def r3239 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-3) z z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 8 z z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z))))) z))), .eq⟩
def r3240 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 8 z z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))))) z)), .le⟩
def r3241 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z))))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))))))), .eq⟩
def r3242 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 25 z z) z))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z) z)), .le⟩
def r3243 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z) z) z))), .le⟩
def r3244 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 5 z z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 6 z z) z))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-8) z z) z)))))))), .le⟩
def r3245 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z))))))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z) z) z))), .le⟩
def r3246 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z))))))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))))))), .le⟩
def r3247 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-3) z z) z))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 8 z z) z)))))))), .eq⟩
def r3248 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 3 z z) z))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 4 z z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-8) z z) z)))))))), .eq⟩
def r3249 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z)) z)), .eq⟩
def r3250 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 7 z z)) z) z) z) z)) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z) z)), .le⟩
def r3251 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z)) z) z)), .le⟩
def r3252 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 5 z z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 6 z z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-8) z z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)))), .le⟩
def r3253 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z)) z) z)), .le⟩
def r3254 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z) z)) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z) z)) z)), .le⟩
def r3255 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-3) z z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 8 z z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z)))), .eq⟩
def r3256 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 3 z z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 4 z z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-8) z z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)))), .eq⟩
def r3257 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 8 z z)) z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z))), .le⟩
def r3258 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z))) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z))))), .le⟩
def r3259 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 6 z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 5 z z)) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-8) z z)) z) z) z)) z))), .le⟩
def r3260 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z))))), .le⟩
def r3261 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)))) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z))))), .le⟩
def r3262 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-3) z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 8 z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z))))), .eq⟩
def r3263 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 3 z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-8) z z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 4 z z)) z) z) z))))), .eq⟩
def r3264 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z) z) z)), .eq⟩
def r3265 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 25 z z)) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z))), .le⟩
def r3266 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)) z)) z)), .le⟩
def r3267 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 6 z z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 5 z z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-8) z z)) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z))), .le⟩
def r3268 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z)) z)) z)), .le⟩
def r3269 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z)) z)), .eq⟩
def r3270 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z)) z)) z)), .le⟩
def r3271 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z))), .le⟩
def r3272 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-8) z z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z))), .le⟩
def r3273 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z)))), .eq⟩
def r3274 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 7 z z)) z) z)) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z))), .le⟩
def r3275 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z))) z))), .le⟩
def r3276 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 5 z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 6 z z)) z) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-8) z z)) z) z)) z)))), .le⟩
def r3277 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z))) z))), .le⟩
def r3278 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)) z)))), .eq⟩
def r3279 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z))) z))), .le⟩
def r3280 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z) z)), .le⟩
def r3281 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-8) z z)) z) z))) z))), .le⟩
def r3282 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 8 z z)) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))) z)), .le⟩
def r3283 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z) z) z) z)), .le⟩
def r3284 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 5 z z)) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 6 z z)) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-8) z z)) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))))), .le⟩
def r3285 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z) z) z) z)), .le⟩
def r3286 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)))) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)))) z)), .eq⟩
def r3287 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z) z) z) z)), .le⟩
def r3288 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z)))) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))))), .le⟩
def r3289 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-8) z z)) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))))), .le⟩
def r3290 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z) z))), .eq⟩
def r3291 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 25 z z)) z)) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z)) z)), .le⟩
def r3292 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z)) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z) z)))), .le⟩
def r3293 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 6 z z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 5 z z)) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-8) z z)) z)) z) z) z))), .le⟩
def r3294 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z) z)))), .le⟩
def r3295 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z)))), .eq⟩
def r3296 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z)) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z) z)))), .le⟩
def r3297 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z)) z)), .le⟩
def r3298 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 8 z z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z) z)))), .le⟩
def r3299 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z)) z) z)), .eq⟩
def r3300 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 7 z z)) z)) z)) z) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z))) z)), .le⟩
def r3301 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z))) z)), .le⟩
def r3302 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 6 z z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 5 z z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-8) z z)) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z))), .le⟩
def r3303 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z))) z)), .le⟩
def r3304 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z))) z)), .eq⟩
def r3305 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z))) z)), .le⟩
def r3306 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z))), .le⟩
def r3307 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 8 z z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z))) z)), .le⟩
def r3308 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 8 z z)) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z))))), .le⟩
def r3309 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) z) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))) z) z))), .le⟩
def r3310 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 5 z z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 6 z z)) z)) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-8) z z)) z)) z))))), .le⟩
def r3311 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))) z) z))), .le⟩
def r3312 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z))))), .eq⟩
def r3313 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) z) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))) z) z))), .le⟩
def r3314 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) z)) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) z) z)), .le⟩
def r3315 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 8 z z)) z)) z))))), .le⟩
def r3316 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z)) z)), .eq⟩
def r3317 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 25 z z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z)))), .le⟩
def r3318 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z)))) z) z)), .le⟩
def r3319 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 5 z z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 6 z z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-8) z z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z)))), .le⟩
def r3320 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z)))) z) z)), .le⟩
def r3321 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z)) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))) z)) z)), .eq⟩
def r3322 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z)))) z) z)), .le⟩
def r3323 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z))) z)) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z)))), .le⟩
def r3324 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 3 z z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 4 z z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-8) z z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z)))), .eq⟩
def r3325 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z)))) z))), .eq⟩
def r3326 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 7 z z)) z)))) z)) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))))))), .le⟩
def r3327 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))))) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))))))), .le⟩
def r3328 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 6 z z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 5 z z)) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-8) z z)) z)))) z))), .le⟩
def r3329 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z)))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))))))), .le⟩
def r3330 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z)))))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))))))), .eq⟩
def r3331 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))))) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))))))), .le⟩
def r3332 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))))) z)), .le⟩
def r3333 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 3 z z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-8) z z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 4 z z)) z))))))), .eq⟩
def r3334 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 8 z z))) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) z) z)), .le⟩
def r3335 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z) z)) z)), .le⟩
def r3336 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 6 z z))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 5 z z))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-8) z z))) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) z))), .le⟩
def r3337 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-4) z z))) z) z) z)) z)), .le⟩
def r3338 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z)) z)), .eq⟩
def r3339 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-4) z z))) z) z) z)) z)), .le⟩
def r3340 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 2 z z))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 2 z z))) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) z))), .le⟩
def r3341 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 3 z z))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 2 z z))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-8) z z))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 4 z z))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) z))), .eq⟩
def r3342 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-4) z z))) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z)))), .eq⟩
def r3343 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 25 z z))) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)) z) z)), .le⟩
def r3344 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)) z) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z)) z))), .le⟩
def r3345 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 5 z z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 6 z z))) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-8) z z))) z) z) z)))), .le⟩
def r3346 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-4) z z))) z) z)) z))), .le⟩
def r3347 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z) z)))), .eq⟩
def r3348 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 2 z z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 3 z z))) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 4 z z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-8) z z))) z) z) z)))), .le⟩
def r3349 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-4) z z))) z) z)) z))), .le⟩
def r3350 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 2 z z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 2 z z))) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-8) z z))) z) z)) z))), .le⟩
def r3351 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-4) z z))) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z))) z)), .eq⟩
def r3352 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 7 z z))) z) z))) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z) z) z)), .le⟩
def r3353 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-2) z z))) z)) z) z) z)), .le⟩
def r3354 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 5 z z))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 6 z z))) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-8) z z))) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z))))), .le⟩
def r3355 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-4) z z))) z)) z) z) z)), .le⟩
def r3356 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z))) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z))) z)), .eq⟩
def r3357 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 2 z z))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 3 z z))) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 4 z z))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-8) z z))) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z))))), .le⟩
def r3358 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-2) z z))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-4) z z))) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z))))), .le⟩
def r3359 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 2 z z))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 2 z z))) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-8) z z))) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z))))), .le⟩
def r3360 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 8 z z))) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z) z))), .le⟩
def r3361 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z)) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-2) z z))) z)) z)))), .le⟩
def r3362 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 6 z z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 5 z z))) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-8) z z))) z)) z) z))), .le⟩
def r3363 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-2) z z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-4) z z))) z)) z)))), .le⟩
def r3364 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z)) z))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-2) z z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z)) z)))), .eq⟩
def r3365 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 3 z z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 2 z z))) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-8) z z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 4 z z))) z)) z)))), .le⟩
def r3366 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-2) z z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-2) z z))) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-4) z z))) z)) z)))), .le⟩
def r3367 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-2) z z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 2 z z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 2 z z))) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-8) z z))) z)) z)))), .le⟩
def r3368 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-4) z z))) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z))) z) z)), .eq⟩
def r3369 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 25 z z))) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))) z))), .le⟩
def r3370 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-2) z z))) z)))) z)), .le⟩
def r3371 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 6 z z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 5 z z))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-8) z z))) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))) z))), .le⟩
def r3372 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-2) z z))) z))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-4) z z))) z)))) z)), .le⟩
def r3373 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z)))) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-2) z z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z)))) z)), .eq⟩
def r3374 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 3 z z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 2 z z))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-8) z z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 4 z z))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))) z))), .le⟩
def r3375 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-2) z z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-2) z z))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-4) z z))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z))) z))), .le⟩
def r3376 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 8 z z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-4) z z))) z)))) z)), .le⟩
def r3377 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-4) z z))) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z)))))), .eq⟩
def r3378 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 7 z z))) z))))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z) z))), .le⟩
def r3379 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z) z) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z) z) z))), .le⟩
def r3380 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 5 z z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 6 z z))) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-8) z z))) z)))))), .le⟩
def r3381 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z))))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z) z) z))), .le⟩
def r3382 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z))))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-2) z z))) z)))))), .eq⟩
def r3383 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 2 z z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 3 z z))) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 4 z z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-8) z z))) z)))))), .le⟩
def r3384 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-2) z z))) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z) z) z))), .le⟩
def r3385 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z))))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 8 z z))) z)))))), .le⟩
def r3386 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 8 z z)))) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z)) z)), .le⟩
def r3387 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z)) z) z)), .le⟩
def r3388 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 5 z z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 6 z z)))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-8) z z)))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z)))), .le⟩
def r3389 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z)) z) z)), .le⟩
def r3390 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z) z)) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z) z)) z)), .eq⟩
def r3391 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 2 z z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 3 z z)))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 4 z z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-8) z z)))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z)))), .le⟩
def r3392 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z) z)))), .le⟩
def r3393 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 8 z z)))) z) z)) z)), .le⟩
def r3394 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z)) z))), .eq⟩
def r3395 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 25 z z)))) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z))) z)), .le⟩
def r3396 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z))) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z))))), .le⟩
def r3397 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 6 z z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 5 z z)))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-8) z z)))) z)) z))), .le⟩
def r3398 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z))))), .le⟩
def r3399 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z)))) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z))))), .eq⟩
def r3400 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 3 z z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 2 z z)))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-8) z z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 4 z z)))) z))))), .le⟩
def r3401 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z))))), .le⟩
def r3402 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 3 z z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 2 z z)))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-8) z z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 4 z z)))) z))))), .eq⟩
def r3403 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-4) z z))))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) z) z) z)), .eq⟩
def r3404 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 7 z z))))) z) z) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z)) z)), .le⟩
def r3405 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z))))) z)) z)), .le⟩
def r3406 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 6 z z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 5 z z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-8) z z))))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z))), .le⟩
def r3407 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z))))) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-4) z z))))) z)) z)), .le⟩
def r3408 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) z)) z)), .eq⟩
def r3409 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 3 z z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-8) z z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 4 z z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z))), .le⟩
def r3410 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-4) z z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) z) z))), .le⟩
def r3411 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 3 z z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-8) z z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 4 z z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z))), .eq⟩
def r3412 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 8 z z))))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z)))), .le⟩
def r3413 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z)))))) z))), .le⟩
def r3414 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 5 z z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 6 z z))))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-8) z z))))) z)))), .le⟩
def r3415 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z)))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-4) z z)))))) z))), .le⟩
def r3416 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z))))) z)))), .eq⟩
def r3417 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z)))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 3 z z))))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 4 z z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-8) z z))))) z)))), .le⟩
def r3418 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z))))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z)))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-4) z z)))))) z))), .le⟩
def r3419 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z)))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 3 z z))))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 4 z z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-8) z z))))) z)))), .eq⟩
def r3420 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 13 z z) z) z) z) z)) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z)) z)), .le⟩
def r3421 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 20 z z) z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-7) z z) z) z) z) z)) z) z))), .le⟩
def r3422 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) z))), .le⟩
def r3423 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) z)))), .eq⟩
def r3424 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 26 z z) z) z) z))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z) z)), .le⟩
def r3425 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)))) z))), .le⟩
def r3426 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)))) z)) z), .le⟩
def r3427 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-3) z z) z) z) z))) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 8 z z) z) z) z))) z)))), .le⟩
def r3428 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))))) z)), .eq⟩
def r3429 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 7 z z) z) z) z))))) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) z) z)), .le⟩
def r3430 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) z) z) z)), .le⟩
def r3431 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) z) z) z) z), .le⟩
def r3432 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-3) z z) z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 8 z z) z) z) z))))) z)), .le⟩
def r3433 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 8 z z) z) z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) z))), .le⟩
def r3434 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z)) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) z)))), .le⟩
def r3435 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) z))) z), .le⟩
def r3436 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-3) z z) z) z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 8 z z) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z) z)))), .le⟩
def r3437 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z)) z) z)), .eq⟩
def r3438 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 26 z z) z) z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z))), .le⟩
def r3439 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z))) z)), .le⟩
def r3440 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 3 z z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z))), .le⟩
def r3441 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z))) z)), .le⟩
def r3442 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z))) z)), .le⟩
def r3443 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 4 z z) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z)) z), .le⟩
def r3444 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z))), .le⟩
def r3445 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-3) z z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z))), .le⟩
def r3446 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z))))), .eq⟩
def r3447 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 7 z z) z) z)) z) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z))), .le⟩
def r3448 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)) z) z))), .le⟩
def r3449 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 3 z z) z) z)) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z) z))))), .le⟩
def r3450 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z)) z) z))), .le⟩
def r3451 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z))))), .le⟩
def r3452 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 4 z z) z) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z)))) z), .le⟩
def r3453 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z) z)), .le⟩
def r3454 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-3) z z) z) z)) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z)) z) z))), .le⟩
def r3455 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 8 z z) z) z)) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z)) z)), .le⟩
def r3456 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z))) z) z)), .le⟩
def r3457 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 3 z z) z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z)))), .le⟩
def r3458 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z))) z) z)), .le⟩
def r3459 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z)) z)) z)), .le⟩
def r3460 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 4 z z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z))) z), .le⟩
def r3461 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) z)) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z)))), .le⟩
def r3462 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-3) z z) z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z)))), .le⟩
def r3463 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z))) z))), .eq⟩
def r3464 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 26 z z) z) z)) z))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)))) z)), .le⟩
def r3465 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)))) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)))))), .le⟩
def r3466 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 3 z z) z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z))) z))), .le⟩
def r3467 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z)))))), .le⟩
def r3468 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)))))), .le⟩
def r3469 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 4 z z) z) z)) z))))) z), .le⟩
def r3470 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)))) z)), .le⟩
def r3471 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-3) z z) z) z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 8 z z) z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z)))))), .le⟩
def r3472 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z) z) z) z)), .eq⟩
def r3473 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 7 z z) z) z))) z) z) z) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z)) z)), .le⟩
def r3474 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z) z)) z)), .le⟩
def r3475 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 3 z z) z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 5 z z) z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z))), .le⟩
def r3476 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z) z)) z)), .le⟩
def r3477 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z)) z)), .le⟩
def r3478 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z)) z), .le⟩
def r3479 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z))), .le⟩
def r3480 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-3) z z) z) z))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 8 z z) z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z) z)) z)), .le⟩
def r3481 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 8 z z) z) z))) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z)))), .le⟩
def r3482 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z)) z))), .le⟩
def r3483 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 5 z z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 3 z z) z) z))) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z))) z) z)))), .le⟩
def r3484 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z)) z))), .le⟩
def r3485 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) z) z)))), .le⟩
def r3486 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z) z))) z), .le⟩
def r3487 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z) z)), .le⟩
def r3488 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-3) z z) z) z))) z) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 8 z z) z) z))) z) z)))), .le⟩
def r3489 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z))) z)), .eq⟩
def r3490 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 26 z z) z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z))))), .le⟩
def r3491 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))) z) z) z)), .le⟩
def r3492 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 5 z z) z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 3 z z) z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z))))), .le⟩
def r3493 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z)))) z) z) z)), .le⟩
def r3494 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) z))) z)), .le⟩
def r3495 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)))) z), .le⟩
def r3496 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z))) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z))))), .le⟩
def r3497 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z))))), .eq⟩
def r3498 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z)))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z) z))), .eq⟩
def r3499 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 7 z z) z) z)))) z) z)) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)))), .le⟩
def r3500 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))) z)))), .le⟩
def r3501 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 3 z z) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 5 z z) z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z)))) z) z))), .le⟩
def r3502 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z)))) z)))), .le⟩
def r3503 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z))) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)))), .le⟩
def r3504 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z)))) z))) z), .le⟩
def r3505 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)) z)), .le⟩
def r3506 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z)))) z)))), .eq⟩
def r3507 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 8 z z) z) z))))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z) z)), .le⟩
def r3508 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))))) z)), .le⟩
def r3509 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 3 z z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 5 z z) z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z))), .le⟩
def r3510 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z)))))) z)), .le⟩
def r3511 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))))) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))))) z)), .le⟩
def r3512 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z)) z), .le⟩
def r3513 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z)))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z))), .le⟩
def r3514 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z))), .eq⟩
def r3515 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))))))), .eq⟩
def r3516 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 26 z z) z) z))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z) z)), .le⟩
def r3517 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 5 z z) z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 3 z z) z) z))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z)))))))), .le⟩
def r3518 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z) z) z) z))), .le⟩
def r3519 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z)))))))), .le⟩
def r3520 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) z) z) z)), .eq⟩
def r3521 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-3) z z) z) z))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-8) z z) z)) z) z) z) z) z))), .le⟩
def r3522 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) z)) z)), .eq⟩
def r3523 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 7 z z) z)) z) z) z) z)) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)) z) z)), .le⟩
def r3524 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z) z) z)) z)), .le⟩
def r3525 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) z)))), .eq⟩
def r3526 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-3) z z) z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-8) z z) z)) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z)))), .le⟩
def r3527 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 8 z z) z)) z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)) z))), .le⟩
def r3528 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)))) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z))))), .le⟩
def r3529 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z))) z)), .eq⟩
def r3530 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-3) z z) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-8) z z) z)) z) z) z))))), .le⟩
def r3531 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) z) z) z)), .eq⟩
def r3532 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 26 z z) z)) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z) z))), .le⟩
def r3533 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z)) z)), .le⟩
def r3534 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) z) z))), .eq⟩
def r3535 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) z)))), .eq⟩
def r3536 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 7 z z) z)) z) z)) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))) z))), .le⟩
def r3537 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 5 z z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 3 z z) z)) z) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-8) z z) z)) z) z)) z)))), .le⟩
def r3538 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z))) z))), .le⟩
def r3539 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z)) z)))), .le⟩
def r3540 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z))) z) z)), .eq⟩
def r3541 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 8 z z) z)) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)))) z)), .le⟩
def r3542 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z)))) z)), .le⟩
def r3543 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)))))), .eq⟩
def r3544 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-3) z z) z)) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 8 z z) z)) z) z)))) z)), .le⟩
def r3545 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z) z))), .eq⟩
def r3546 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 26 z z) z)) z)) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z)) z)), .le⟩
def r3547 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z)))), .le⟩
def r3548 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z)) z)), .eq⟩
def r3549 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 4 z z) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-8) z z) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 4 z z) z)) z)) z) z)))), .eq⟩
def r3550 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)) z) z)), .eq⟩
def r3551 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 7 z z) z)) z)) z)) z) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z))) z)), .le⟩
def r3552 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z))) z)), .le⟩
def r3553 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)) z))), .eq⟩
def r3554 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 4 z z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-8) z z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 4 z z) z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z))), .eq⟩
def r3555 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 8 z z) z)) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z))))), .le⟩
def r3556 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 5 z z) z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 3 z z) z)) z)) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-8) z z) z)) z)) z))))), .le⟩
def r3557 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z))) z) z))), .le⟩
def r3558 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z)) z))))), .le⟩
def r3559 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) z) z) z)), .eq⟩
def r3560 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 4 z z) z)) z)) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 4 z z) z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-8) z z) z)) z)) z))))), .eq⟩
def r3561 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) z)) z)), .eq⟩
def r3562 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 26 z z) z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z)))), .le⟩
def r3563 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z))) z)) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z))) z)) z)), .le⟩
def r3564 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-3) z z) z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 8 z z) z)) z))) z)) z)), .le⟩
def r3565 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) z)) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z)))), .le⟩
def r3566 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-3) z z) z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-8) z z) z)) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z)))), .le⟩
def r3567 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)))) z))), .eq⟩
def r3568 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 7 z z) z)) z)))) z)) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))))))), .le⟩
def r3569 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)))))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))))))), .le⟩
def r3570 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-3) z z) z)) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 8 z z) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-4) z z) z)) z))))))), .le⟩
def r3571 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))))) z)), .le⟩
def r3572 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-3) z z) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-8) z z) z)) z))))))), .le⟩
def r3573 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 8 z z) z))) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z) z) z)), .le⟩
def r3574 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z) z) z)) z)), .le⟩
def r3575 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z) z))), .le⟩
def r3576 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-3) z z) z))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-8) z z) z))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z) z))), .le⟩
def r3577 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z) z) z)))), .eq⟩
def r3578 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 26 z z) z))) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)) z) z)), .le⟩
def r3579 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)) z) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z) z)) z))), .le⟩
def r3580 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 5 z z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 3 z z) z))) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-8) z z) z))) z) z) z)))), .le⟩
def r3581 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z) z)) z))), .le⟩
def r3582 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z) z) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z) z) z)))), .le⟩
def r3583 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-3) z z) z))) z) z) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 8 z z) z))) z) z) z)))), .le⟩
def r3584 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)) z) z)), .le⟩
def r3585 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z) z))) z)), .eq⟩
def r3586 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 7 z z) z))) z) z))) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z) z) z)), .le⟩
def r3587 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z)) z) z) z)), .le⟩
def r3588 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 5 z z) z))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 3 z z) z))) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-8) z z) z))) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z))))), .le⟩
def r3589 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z)) z) z) z)), .le⟩
def r3590 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z) z))) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z) z))) z)), .le⟩
def r3591 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-3) z z) z))) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 8 z z) z))) z) z))) z)), .le⟩
def r3592 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z) z))) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z) z))))), .le⟩
def r3593 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 8 z z) z))) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z) z))), .le⟩
def r3594 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z)) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z)) z)))), .le⟩
def r3595 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 3 z z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 5 z z) z))) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-8) z z) z))) z)) z) z))), .le⟩
def r3596 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z)) z)))), .le⟩
def r3597 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z)) z))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z)) z)))), .le⟩
def r3598 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-3) z z) z))) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 8 z z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z)) z)))), .le⟩
def r3599 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z)) z)) z)), .le⟩
def r3600 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z))) z) z)), .eq⟩
def r3601 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 26 z z) z))) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))) z))), .le⟩
def r3602 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z)))) z)), .le⟩
def r3603 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 3 z z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 5 z z) z))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-8) z z) z))) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))) z))), .le⟩
def r3604 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z)))) z)), .le⟩
def r3605 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z)))) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z)))) z)), .le⟩
def r3606 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-3) z z) z))) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 8 z z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z)))) z)), .le⟩
def r3607 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))) z))), .le⟩
def r3608 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 4 z z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-8) z z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 4 z z) z))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))) z))), .eq⟩
def r3609 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-4) z z) z))) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z)))))), .eq⟩
def r3610 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 7 z z) z))) z))))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z) z))), .le⟩
def r3611 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z) z) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) z) z) z))), .le⟩
def r3612 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 5 z z) z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 3 z z) z))) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-8) z z) z))) z)))))), .le⟩
def r3613 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-1) z z) z))) z))))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))) z) z) z))), .le⟩
def r3614 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 2 z z) z))) z))))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-2) z z) z))) z)))))), .le⟩
def r3615 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-3) z z) z))) z))))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 8 z z) z))) z)))))), .le⟩
def r3616 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 1 z z) z))) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z) z) z)), .le⟩
def r3617 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 4 z z) z))) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 4 z z) z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n (-8) z z) z))) z)))))), .eq⟩
def r3618 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 8 z z) z)))) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z)) z)), .le⟩
def r3619 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) z)) z) z)), .le⟩
def r3620 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 5 z z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 3 z z) z)))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-8) z z) z)))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z)))), .le⟩
def r3621 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))) z)) z) z)), .le⟩
def r3622 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))) z) z)) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) z) z)) z)), .le⟩
def r3623 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-3) z z) z)))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 8 z z) z)))) z) z)) z)), .le⟩
def r3624 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z) z)) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z)))), .le⟩
def r3625 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 4 z z) z)))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 4 z z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-8) z z) z)))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z) z)))), .eq⟩
def r3626 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z)) z))), .eq⟩
def r3627 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 26 z z) z)))) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z))) z)), .le⟩
def r3628 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z))) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) z))))), .le⟩
def r3629 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 3 z z) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 5 z z) z)))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-8) z z) z)))) z)) z))), .le⟩
def r3630 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))) z))))), .le⟩
def r3631 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z)))) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z))))), .le⟩
def r3632 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 8 z z) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))) z))))), .eq⟩
def r3633 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-3) z z) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n (-8) z z) z)))) z))))), .le⟩
def r3634 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z))))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z))))) z) z) z)), .eq⟩
def r3635 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 7 z z) z))))) z) z) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z)) z)), .le⟩
def r3636 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z))))) z)) z)), .le⟩
def r3637 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 3 z z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 5 z z) z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-8) z z) z))))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z) z))), .le⟩
def r3638 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z))))) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z))))) z)) z)), .le⟩
def r3639 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z))))) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z))))) z)) z)), .le⟩
def r3640 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 8 z z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z))))) z) z))), .eq⟩
def r3641 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-3) z z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z))))) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-8) z z) z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z) z))), .le⟩
def r3642 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 8 z z) z))))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z)))), .le⟩
def r3643 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))))) z) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))))) z))), .le⟩
def r3644 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 5 z z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 3 z z) z))))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-8) z z) z))))) z)))), .le⟩
def r3645 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))))) z))), .le⟩
def r3646 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z))))) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z))))) z)))), .le⟩
def r3647 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z))))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z)))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 8 z z) z))))) z)))), .eq⟩
def r3648 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-3) z z) z))))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-8) z z) z)))))) z))), .le⟩
def r3649 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z))))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z))))))) z)), .eq⟩
def r3650 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 26 z z) z))))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))))))), .le⟩
def r3651 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z) z) z) z) z)), .le⟩
def r3652 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 5 z z)) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 3 z z) z))))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-8) z z) z))))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))))))), .le⟩
def r3653 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z))))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z)))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z) z) z) z) z)), .le⟩
def r3654 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 2 z z) z))))))) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-2) z z) z))))))) z)), .le⟩
def r3655 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-4) z z) z))))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 8 z z) z))))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 1 z z) z))))))))), .eq⟩
def r3656 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-3) z z) z))))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n (-1) z z) z)))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 8 z z) z))))))) z)), .le⟩
def r3657 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z) z) z))), .eq⟩
def r3658 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 7 z z)) z) z) z) z) z) z)) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z)))), .le⟩
def r3659 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z)) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z) z) z)))), .le⟩
def r3660 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 3 z z)) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 5 z z)) z) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-8) z z)) z) z) z) z) z) z))), .le⟩
def r3661 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z) z) z)))), .le⟩
def r3662 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z) z)))), .le⟩
def r3663 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 8 z z)) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z) z) z)))), .eq⟩
def r3664 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-3) z z)) z) z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 8 z z)) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z) z) z)))), .le⟩
def r3665 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 8 z z)) z) z) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)) z) z)), .le⟩
def r3666 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z) z))) z)), .le⟩
def r3667 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 3 z z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 5 z z)) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-8) z z)) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)) z))), .le⟩
def r3668 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z) z))) z)), .le⟩
def r3669 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z))) z)), .le⟩
def r3670 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 8 z z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z)) z))), .eq⟩
def r3671 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-3) z z)) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 8 z z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z) z))) z)), .le⟩
def r3672 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z) z))))), .eq⟩
def r3673 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 26 z z)) z) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z) z) z)), .le⟩
def r3674 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z) z) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z)) z) z))), .le⟩
def r3675 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 5 z z)) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 3 z z)) z) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-8) z z)) z) z) z) z))))), .le⟩
def r3676 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z)) z) z))), .le⟩
def r3677 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z) z))))), .le⟩
def r3678 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 8 z z)) z) z) z) z))))), .eq⟩
def r3679 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 4 z z)) z) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 4 z z)) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-8) z z)) z) z) z) z))))), .eq⟩
def r3680 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)) z)) z)), .eq⟩
def r3681 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 7 z z)) z) z) z)) z)) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z))) z) z)), .le⟩
def r3682 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z))) z) z)), .le⟩
def r3683 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 5 z z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 3 z z)) z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-8) z z)) z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z)))), .le⟩
def r3684 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z))) z) z)), .le⟩
def r3685 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z)) z)) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z)) z)) z)), .le⟩
def r3686 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 8 z z)) z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)) z)))), .eq⟩
def r3687 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 4 z z)) z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 4 z z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-8) z z)) z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)) z)))), .eq⟩
def r3688 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 8 z z)) z) z) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z))) z))), .le⟩
def r3689 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)))) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z)))))), .le⟩
def r3690 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 3 z z)) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 5 z z)) z) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-8) z z)) z) z) z))) z))), .le⟩
def r3691 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z)))))), .le⟩
def r3692 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z))))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)))))), .le⟩
def r3693 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-2) z z)) z) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 8 z z)) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) z) z) z)))))), .eq⟩
def r3694 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 4 z z)) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 2 z z)) z) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n (-8) z z)) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 4 z z)) z) z) z)))))), .eq⟩
def r3695 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z) z) z) z)), .eq⟩
def r3696 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 26 z z)) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z) z))), .le⟩
def r3697 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)) z) z)) z)), .le⟩
def r3698 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 3 z z)) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 5 z z)) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-8) z z)) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z) z))), .le⟩
def r3699 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z)) z) z)) z)), .le⟩
def r3700 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z) z)) z)), .eq⟩
def r3701 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z)) z) z)) z)), .le⟩
def r3702 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z)) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z) z))), .le⟩
def r3703 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-3) z z)) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-8) z z)) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z) z))), .le⟩
def r3704 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z)) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z) z)))), .eq⟩
def r3705 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 7 z z)) z) z)) z) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z)) z))), .le⟩
def r3706 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z)) z) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)) z)) z))), .le⟩
def r3707 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 5 z z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 3 z z)) z) z)) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-8) z z)) z) z)) z) z)))), .le⟩
def r3708 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z)) z)) z))), .le⟩
def r3709 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)) z) z)))), .eq⟩
def r3710 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)) z) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z)) z)) z))), .le⟩
def r3711 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z)) z) z)), .le⟩
def r3712 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-3) z z)) z) z)) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-8) z z)) z) z)) z)) z))), .le⟩
def r3713 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 8 z z)) z) z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z))) z)), .le⟩
def r3714 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z))) z) z) z)), .le⟩
def r3715 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 5 z z)) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 3 z z)) z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-8) z z)) z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z))))), .le⟩
def r3716 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z))) z) z) z)), .le⟩
def r3717 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z))) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)) z))) z)), .eq⟩
def r3718 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z))) z) z) z)), .le⟩
def r3719 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)) z))) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z))))), .le⟩
def r3720 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-3) z z)) z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-8) z z)) z) z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)) z))))), .le⟩
def r3721 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) z) z))), .eq⟩
def r3722 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 26 z z)) z) z))) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z)) z)), .le⟩
def r3723 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z)) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z))) z)))), .le⟩
def r3724 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 3 z z)) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 5 z z)) z) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-8) z z)) z) z))) z) z))), .le⟩
def r3725 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z))) z)))), .le⟩
def r3726 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) z))) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) z)))), .eq⟩
def r3727 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z))) z) z)) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z))) z)))), .le⟩
def r3728 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z)) z)), .le⟩
def r3729 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-3) z z)) z) z))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 8 z z)) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z))) z)))), .le⟩
def r3730 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)))) z) z)), .eq⟩
def r3731 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 7 z z)) z) z)))) z) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))))) z)), .le⟩
def r3732 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z))))) z)), .le⟩
def r3733 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 3 z z)) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 5 z z)) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-8) z z)) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))) z))), .le⟩
def r3734 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z))))) z)), .le⟩
def r3735 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))))) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z))))) z)), .eq⟩
def r3736 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z))))) z)), .le⟩
def r3737 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 2 z z)) z) z))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))) z))), .le⟩
def r3738 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-3) z z)) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 8 z z)) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-4) z z)) z) z))))) z)), .le⟩
def r3739 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 8 z z)) z) z)))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z))))))), .le⟩
def r3740 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z) z) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z) z) z) z))), .le⟩
def r3741 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 5 z z)) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 3 z z)) z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-8) z z)) z) z))))))), .le⟩
def r3742 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-1) z z)) z) z)))))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z) z) z) z))), .le⟩
def r3743 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)))))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z))))))), .eq⟩
def r3744 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-2) z z)) z) z)))))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z) z) z) z))), .le⟩
def r3745 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 1 z z)) z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z) z) z)), .le⟩
def r3746 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n (-3) z z)) z) z)))))) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 8 z z)) z) z))))))), .le⟩
def r3747 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z) z)) z)), .eq⟩
def r3748 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 26 z z)) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z)))), .le⟩
def r3749 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z) z)) z) z)), .le⟩
def r3750 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 5 z z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 3 z z)) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-8) z z)) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z)))), .le⟩
def r3751 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z) z)) z) z)), .le⟩
def r3752 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z) z)) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z) z) z)) z)), .eq⟩
def r3753 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z) z)) z) z)), .le⟩
def r3754 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z) z)) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z)))), .le⟩
def r3755 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 4 z z)) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 4 z z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-8) z z)) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z) z)))), .eq⟩
def r3756 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z)) z))), .eq⟩
def r3757 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 7 z z)) z)) z) z)) z)) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z))))), .le⟩
def r3758 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z))) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z) z))))), .le⟩
def r3759 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 3 z z)) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 5 z z)) z)) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-8) z z)) z)) z) z)) z))), .le⟩
def r3760 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z) z))))), .le⟩
def r3761 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z)))) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z))))), .eq⟩
def r3762 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z) z)) z)) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z) z))))), .le⟩
def r3763 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) z)) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z))) z)), .le⟩
def r3764 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 4 z z)) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) z)) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n (-8) z z)) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 4 z z)) z)) z) z))))), .eq⟩
def r3765 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 8 z z)) z)) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z) z) z)), .le⟩
def r3766 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z)) z)) z)), .le⟩
def r3767 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 3 z z)) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 5 z z)) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-8) z z)) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z) z))), .le⟩
def r3768 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z)) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z)) z)) z)), .le⟩
def r3769 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z)) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z)) z)) z)), .eq⟩
def r3770 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z)) z)) z)), .le⟩
def r3771 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) z)) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z) z))), .le⟩
def r3772 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 4 z z)) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-8) z z)) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 4 z z)) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z) z))), .eq⟩
def r3773 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z)) z)))), .eq⟩
def r3774 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 26 z z)) z)) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z))) z) z)), .le⟩
def r3775 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z))) z) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z))) z))), .le⟩
def r3776 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 5 z z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 3 z z)) z)) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-8) z z)) z)) z)) z)))), .le⟩
def r3777 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z))) z))), .le⟩
def r3778 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z)) z))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z)) z)))), .eq⟩
def r3779 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 4 z z)) z)) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 4 z z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-8) z z)) z)) z)) z)))), .le⟩
def r3780 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-3) z z)) z)) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z))) z))), .le⟩
def r3781 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 2 z z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-3) z z)) z)) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-8) z z)) z)) z))) z))), .le⟩
def r3782 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) z)) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z)))) z)), .eq⟩
def r3783 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 7 z z)) z)) z)))) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) z) z) z)), .le⟩
def r3784 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))) z) z) z) z)), .le⟩
def r3785 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 5 z z)) z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 3 z z)) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-8) z z)) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)))))), .le⟩
def r3786 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))) z) z) z) z)), .le⟩
def r3787 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z)))) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z)))) z)), .eq⟩
def r3788 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 4 z z)) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 4 z z)) z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-8) z z)) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)))))), .le⟩
def r3789 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-3) z z)) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 1 z z)) z)) z)))))), .le⟩
def r3790 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-3) z z)) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-2) z z)) z)) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-8) z z)) z))) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n (-1) z z)) z)) z)))))), .le⟩
def r3791 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 8 z z)) z))) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) z) z))), .le⟩
def r3792 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) z)) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))) z) z)))), .le⟩
def r3793 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 3 z z)) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 5 z z)) z))) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-8) z z)) z))) z) z) z))), .le⟩
def r3794 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))) z) z)))), .le⟩
def r3795 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z) z)))), .eq⟩
def r3796 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 4 z z)) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z))) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-8) z z)) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 4 z z)) z))) z) z)))), .le⟩
def r3797 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-3) z z)) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))) z) z)))), .le⟩
def r3798 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-3) z z)) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z))) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-8) z z)) z))) z) z)))), .le⟩
def r3799 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z)) z) z)), .eq⟩
def r3800 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 26 z z)) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z)) z))), .le⟩
def r3801 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))) z))) z)), .le⟩
def r3802 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 3 z z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 5 z z)) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-8) z z)) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z)) z))), .le⟩
def r3803 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))) z))) z)), .le⟩
def r3804 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z))) z)), .eq⟩
def r3805 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 4 z z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-8) z z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 4 z z)) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z)) z))), .le⟩
def r3806 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-3) z z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z)) z))), .le⟩
def r3807 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-3) z z)) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 8 z z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))) z))) z)), .le⟩
def r3808 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z))))), .eq⟩
def r3809 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 7 z z)) z))) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) z) z))), .le⟩
def r3810 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) z) z) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z)))) z) z))), .le⟩
def r3811 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 5 z z)) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 3 z z)) z))) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-8) z z)) z))) z))))), .le⟩
def r3812 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z)))) z) z))), .le⟩
def r3813 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))) z))))), .eq⟩
def r3814 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 4 z z)) z))) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 4 z z)) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-8) z z)) z))) z))))), .le⟩
def r3815 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-3) z z)) z))) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z)))) z) z))), .le⟩
def r3816 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n (-3) z z)) z))) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 8 z z)) z))) z))))), .le⟩
def r3817 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 8 z z)) z)))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) z)) z)), .le⟩
def r3818 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))))) z) z)), .le⟩
def r3819 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 5 z z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 3 z z)) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-8) z z)) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) z)))), .le⟩
def r3820 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z)))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))))) z) z)), .le⟩
def r3821 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z)))) z)) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z)))) z)) z)), .eq⟩
def r3822 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 4 z z)) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z)))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 4 z z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-8) z z)) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) z)))), .le⟩
def r3823 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-3) z z)) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z)))) z)))), .le⟩
def r3824 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-3) z z)) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 8 z z)) z)))) z)) z)), .le⟩
def r3825 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z))))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))))) z))), .eq⟩
def r3826 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 26 z z)) z))))) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))))) z)), .le⟩
def r3827 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))))) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z)))))))), .le⟩
def r3828 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 3 z z)) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 5 z z)) z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-8) z z)) z))))) z))), .le⟩
def r3829 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z)))))))), .le⟩
def r3830 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z))))))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z)))))))), .eq⟩
def r3831 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 4 z z)) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-8) z z)) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 4 z z)) z)))))))), .le⟩
def r3832 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-3) z z)) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-2) z z)) z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z)))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-4) z z)) z)))))))), .le⟩
def r3833 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 1 z z)) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 4 z z)) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 2 z z)) z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-1) z z)) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n (-8) z z)) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 4 z z)) z)))))))), .eq⟩
def r3834 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-4) z z))) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z) z) z) z)), .eq⟩
def r3835 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 7 z z))) z) z) z) z) z) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) z)) z)), .le⟩
def r3836 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z) z) z)) z)), .le⟩
def r3837 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 3 z z))) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 5 z z))) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-8) z z))) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) z) z))), .le⟩
def r3838 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-4) z z))) z) z) z) z)) z)), .le⟩
def r3839 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z) z)) z)), .eq⟩
def r3840 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 4 z z))) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 2 z z))) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-8) z z))) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 4 z z))) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) z) z))), .le⟩
def r3841 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-3) z z))) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-4) z z))) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z) z) z))), .le⟩
def r3842 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 4 z z))) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 2 z z))) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-8) z z))) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 4 z z))) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) z) z))), .eq⟩
def r3843 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 8 z z))) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) z)))), .le⟩
def r3844 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z)) z) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z) z)) z))), .le⟩
def r3845 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 5 z z))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 3 z z))) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-8) z z))) z) z) z) z)))), .le⟩
def r3846 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-4) z z))) z) z) z)) z))), .le⟩
def r3847 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z) z))) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z) z) z)))), .eq⟩
def r3848 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 2 z z))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 4 z z))) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 4 z z))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-8) z z))) z) z) z) z)))), .le⟩
def r3849 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-2) z z))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-3) z z))) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-4) z z))) z) z) z)) z))), .le⟩
def r3850 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 2 z z))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 4 z z))) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-1) z z))) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 4 z z))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n (-8) z z))) z) z) z) z)))), .eq⟩
def r3851 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 13 z z))) z)) z) z) z))), .le⟩
def r3852 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-7) z z))) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 20 z z))) z)) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-11) z z))) z)) z) z) z))), .le⟩
def r3853 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n (-1) z z))) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 2 z z))) z)) z) z))) z), .le⟩
def r3854 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z) z) z)))), .eq⟩
def r3855 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 26 z z)))) z) z) z)))), .le⟩
def r3856 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z) z)))), .le⟩
def r3857 : Row := ⟨(n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z) z)) z))), .le⟩
def r3858 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 8 z z)))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z) z) z)))), .le⟩
def r3859 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z) z))) z)), .eq⟩
def r3860 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)) z) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 7 z z)))) z) z))) z)), .le⟩
def r3861 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z)) z) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z))))), .le⟩
def r3862 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z)) z) z) z)), .le⟩
def r3863 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 8 z z)))) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z) z))))), .le⟩
def r3864 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 8 z z)))) z)) z) z))), .le⟩
def r3865 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z))) z) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)) z) z))), .le⟩
def r3866 : Row := ⟨(n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z)) z)))), .le⟩
def r3867 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 8 z z)))) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z)) z) z))), .le⟩
def r3868 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z))) z) z)), .eq⟩
def r3869 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)))) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 26 z z)))) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z))) z))), .le⟩
def r3870 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z))))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z))) z))), .le⟩
def r3871 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-8) z z)))) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 2 z z)))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 5 z z)))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z))) z))), .le⟩
def r3872 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z))))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z))) z))), .le⟩
def r3873 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 2 z z)))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)))) z)), .le⟩
def r3874 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 4 z z)))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z))) z))), .le⟩
def r3875 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 2 z z)))) z)))) z)), .le⟩
def r3876 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-8) z z)))) z))))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-6) z z)))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 2 z z)))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z))) z))), .le⟩
def r3877 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-4) z z)))) z)))))), .eq⟩
def r3878 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z)) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 7 z z)))) z)))))), .le⟩
def r3879 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z))))) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-1) z z)))) z)))))), .le⟩
def r3880 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-8) z z))))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 5 z z))))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 2 z z)))) z)))))), .le⟩
def r3881 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-4) z z))))) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z))))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-2) z z)))) z)))))), .le⟩
def r3882 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z))))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z) z))), .le⟩
def r3883 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 4 z z))))) z) z) z))), .le⟩
def r3884 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z))))) z) z) z))), .le⟩
def r3885 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-8) z z))))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z))))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z))))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n (-6) z z)))) z)))))), .le⟩
def r3886 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 8 z z))))) z) z)) z)), .le⟩
def r3887 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z))))) z)) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z)))), .le⟩
def r3888 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-8) z z))))) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 5 z z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z))))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z)))), .le⟩
def r3889 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-4) z z))))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z))))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z))))) z) z)))), .le⟩
def r3890 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z))))) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z)) z) z)), .le⟩
def r3891 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 4 z z))))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z) z)))), .le⟩
def r3892 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z))))) z)) z) z)), .le⟩
def r3893 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-8) z z))))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-6) z z))))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z))))) z) z)))), .le⟩
def r3894 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-4) z z))))) z)) z))), .eq⟩
def r3895 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 26 z z))))) z)) z))), .le⟩
def r3896 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z)))))) z) z) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z)) z))), .le⟩
def r3897 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-8) z z))))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z))))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 5 z z))))) z))))), .le⟩
def r3898 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-4) z z)))))) z) z) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z))))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z))))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))) z))))), .le⟩
def r3899 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z))))) z))) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z))))), .le⟩
def r3900 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 4 z z))))) z))))), .le⟩
def r3901 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z))))) z))))), .le⟩
def r3902 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-4) z z)))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 8 z z))))) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n (-4) z z))))) z)) z))), .le⟩
def r3903 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z)))))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-4) z z)))))) z) z) z)), .eq⟩
def r3904 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 7 z z)))))) z) z) z)), .le⟩
def r3905 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z)))))) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z) z))), .le⟩
def r3906 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-8) z z)))))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z)))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 5 z z)))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z) z))), .le⟩
def r3907 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-4) z z)))))) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z)))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z)))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z)))))) z) z))), .le⟩
def r3908 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z)))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z)) z)), .le⟩
def r3909 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 4 z z)))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z) z))), .le⟩
def r3910 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z)))))) z)) z)), .le⟩
def r3911 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 8 z z)))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-4) z z)))))) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-4) z z)))))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z) z))), .le⟩
def r3912 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 8 z z)))))) z)))), .le⟩
def r3913 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z)))))))) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))) z)))), .le⟩
def r3914 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-8) z z))))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 5 z z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z)))))) z)))), .le⟩
def r3915 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-4) z z)))))))) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z))))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z)))))) z)))), .le⟩
def r3916 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z))))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))))) z))), .le⟩
def r3917 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 4 z z))))))) z))), .le⟩
def r3918 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z))))))) z))), .le⟩
def r3919 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 8 z z))))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-4) z z)))))))) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z))))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-4) z z)))))) z)))), .le⟩
def r3920 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z))))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-4) z z)))))))) z)), .eq⟩
def r3921 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) z) z) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 26 z z)))))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))))))), .le⟩
def r3922 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z) z) z) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))))))), .le⟩
def r3923 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-8) z z))))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 5 z z) z) z) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z)))))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))))))), .le⟩
def r3924 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z)))))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-2) z z)))))))))), .le⟩
def r3925 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 2 z z))))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) z) z) z)), .le⟩
def r3926 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 4 z z) z) z) z) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-1) z z)))))))))), .le⟩
def r3927 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z) z) z) z) z)), .le⟩
def r3928 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 4 z z) z) z) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n (-8) z z))))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 4 z z)))))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 1 z z)))))))))), .eq⟩
def r3929 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z) z) z) z) z))), .eq⟩
def r3930 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z)) z) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 7 z z) z) z) z) z) z) z) z) z))), .le⟩
def r3931 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z) z)) z) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) z) z))), .le⟩
def r3932 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 5 z z) z) z) z) z) z) z) z)))), .le⟩
def r3933 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z) z) z)) z) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z) z) z)))), .le⟩
def r3934 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z) z) z)) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) z)))), .le⟩
def r3935 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 4 z z) z) z) z) z) z) z) z)))), .le⟩
def r3936 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z) z) z)))), .le⟩
def r3937 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 4 z z) z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 4 z z) z) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z) z) z)))), .eq⟩
def r3938 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 8 z z) z) z) z) z) z) z)) z) z)), .le⟩
def r3939 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z) z)))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z)) z))), .le⟩
def r3940 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 5 z z) z) z) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z)) z))), .le⟩
def r3941 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z) z) z)))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z) z)) z))), .le⟩
def r3942 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z))) z)), .le⟩
def r3943 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 4 z z) z) z) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z)) z))), .le⟩
def r3944 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z) z))) z)), .le⟩
def r3945 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 4 z z) z) z) z) z) z) z)))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 4 z z) z) z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z) z)) z))), .eq⟩
def r3946 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z) z) z))))), .eq⟩
def r3947 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 26 z z) z) z) z) z) z) z))))), .le⟩
def r3948 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z)) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z) z))))), .le⟩
def r3949 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 5 z z) z) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z) z))))), .le⟩
def r3950 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z) z)) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z) z))))), .le⟩
def r3951 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z) z))), .le⟩
def r3952 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z)) z) z))), .eq⟩
def r3953 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-6) z z) z) z) z) z) z) z))))), .le⟩
def r3954 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z) z)) z)) z)), .eq⟩
def r3955 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z))) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 7 z z) z) z) z) z) z)) z)) z)), .le⟩
def r3956 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z))) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z)))), .le⟩
def r3957 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 5 z z) z) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z)))), .le⟩
def r3958 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z)) z)))), .le⟩
def r3959 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z))) z) z)), .le⟩
def r3960 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)) z)))), .eq⟩
def r3961 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-6) z z) z) z) z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z)) z)))), .le⟩
def r3962 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 8 z z) z) z) z) z) z))) z))), .le⟩
def r3963 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z)) z) z) z) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z))) z))), .le⟩
def r3964 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 5 z z) z) z) z) z) z)))))), .le⟩
def r3965 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z)) z) z) z) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z)))))), .le⟩
def r3966 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z)))) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)))))), .le⟩
def r3967 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z)))))), .eq⟩
def r3968 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n (-6) z z) z) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z) z)))))), .le⟩
def r3969 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z)) z) z) z) z)), .eq⟩
def r3970 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 26 z z) z) z) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) z) z))), .le⟩
def r3971 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z)) z) z))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) z) z))), .le⟩
def r3972 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 5 z z) z) z) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) z) z))), .le⟩
def r3973 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z)) z) z))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z)) z) z) z))), .le⟩
def r3974 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) z)) z)), .le⟩
def r3975 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) z) z))), .eq⟩
def r3976 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 8 z z) z) z) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z)) z) z))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) z) z))), .le⟩
def r3977 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z)) z) z)))), .eq⟩
def r3978 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z))) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 7 z z) z) z) z) z)) z) z)))), .le⟩
def r3979 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z)) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z) z)))), .le⟩
def r3980 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 5 z z) z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z)) z) z)))), .le⟩
def r3981 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z)) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z)) z) z)))), .le⟩
def r3982 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z)) z))), .le⟩
def r3983 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z)) z)) z))), .eq⟩
def r3984 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 8 z z) z) z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z)) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z)) z) z)))), .le⟩
def r3985 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 8 z z) z) z) z) z)) z))) z)), .le⟩
def r3986 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z))) z) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z))))), .le⟩
def r3987 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z)) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 5 z z) z) z) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z))))), .le⟩
def r3988 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z)) z))))), .le⟩
def r3989 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z)) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z) z) z)), .le⟩
def r3990 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z))))), .eq⟩
def r3991 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 8 z z) z) z) z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)) z))))), .le⟩
def r3992 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z))) z) z))), .eq⟩
def r3993 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 26 z z) z) z) z) z))) z) z))), .le⟩
def r3994 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z)))) z) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z) z))), .le⟩
def r3995 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 5 z z) z) z) z) z))) z)))), .le⟩
def r3996 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z)))) z) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z))) z)))), .le⟩
def r3997 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z))) z)) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z)))), .le⟩
def r3998 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z))) z)))), .eq⟩
def r3999 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 4 z z) z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 4 z z) z) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z))) z)))), .eq⟩
def r4000 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z)))) z) z)), .eq⟩
def r4001 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)))))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 7 z z) z) z) z) z)))) z) z)), .le⟩
def r4002 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z)))))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)))) z))), .le⟩
def r4003 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 5 z z) z) z) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)))) z))), .le⟩
def r4004 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) z) z) z)))))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z)))) z))), .le⟩
def r4005 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))))) z)), .le⟩
def r4006 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z)))) z))), .eq⟩
def r4007 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-8) z z) z) z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 4 z z) z) z) z) z)))))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 4 z z) z) z) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) z)))) z))), .eq⟩
def r4008 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 8 z z) z) z) z) z))))))), .le⟩
def r4009 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) z))))))), .le⟩
def r4010 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 5 z z) z) z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 2 z z) z) z) z) z))))))), .le⟩
def r4011 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n (-2) z z) z) z) z) z))))))), .le⟩
def r4012 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z) z))), .le⟩
def r4013 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z) z) z) z))), .eq⟩
def r4014 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 4 z z) z) z) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 4 z z) z) z) z) z))))))), .eq⟩
def r4015 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z) z) z)) z)), .eq⟩
def r4016 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z)) z) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 26 z z) z) z) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z)))), .le⟩
def r4017 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z) z)) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z)))), .le⟩
def r4018 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z)) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 5 z z) z) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z)))), .le⟩
def r4019 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z) z) z)))), .le⟩
def r4020 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z) z) z)) z)), .le⟩
def r4021 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 8 z z) z) z) z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z) z)))), .le⟩
def r4022 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z) z)) z) z)), .le⟩
def r4023 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-6) z z) z) z) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z) z) z)))), .le⟩
def r4024 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z) z)) z))), .eq⟩
def r4025 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)) z) z) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 7 z z) z) z) z)) z) z)) z))), .le⟩
def r4026 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z)) z) z) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z)) z))), .le⟩
def r4027 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z)) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 5 z z) z) z) z)) z) z))))), .le⟩
def r4028 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z)) z) z) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) z))))), .le⟩
def r4029 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z) z))))), .le⟩
def r4030 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 8 z z) z) z) z)) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z) z)) z))), .le⟩
def r4031 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z) z))))), .le⟩
def r4032 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z)) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-6) z z) z) z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z) z))))), .le⟩
def r4033 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 8 z z) z) z) z)) z)) z) z) z)), .le⟩
def r4034 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z)) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)) z) z))), .le⟩
def r4035 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 5 z z) z) z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)) z) z))), .le⟩
def r4036 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z)) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z)) z) z))), .le⟩
def r4037 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z)) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z)) z)) z)), .le⟩
def r4038 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 8 z z) z) z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z)) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)) z) z))), .le⟩
def r4039 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z)) z)) z)), .le⟩
def r4040 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z)) z)) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-6) z z) z) z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z)) z) z))), .le⟩
def r4041 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z)) z)))), .eq⟩
def r4042 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 26 z z) z) z) z)) z)) z)))), .le⟩
def r4043 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z)))) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)) z)))), .le⟩
def r4044 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 5 z z) z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z)) z)))), .le⟩
def r4045 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z)))) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z)) z)))), .le⟩
def r4046 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z)) z)))), .le⟩
def r4047 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 8 z z) z) z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z)))) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z)) z)))), .le⟩
def r4048 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z))) z))), .le⟩
def r4049 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z)))) z)), .eq⟩
def r4050 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 7 z z) z) z) z)) z)))) z)), .le⟩
def r4051 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z))) z) z) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)))))), .le⟩
def r4052 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z)) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 5 z z) z) z) z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)))))), .le⟩
def r4053 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z)))))), .le⟩
def r4054 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)) z)))) z)), .le⟩
def r4055 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 8 z z) z) z) z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) z)))))), .le⟩
def r4056 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z))) z) z) z) z)), .le⟩
def r4057 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 8 z z) z) z) z))) z) z) z))), .le⟩
def r4058 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z))) z)) z) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z) z))), .le⟩
def r4059 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 5 z z) z) z) z))) z) z)))), .le⟩
def r4060 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z))) z)) z) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) z) z)))), .le⟩
def r4061 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z))) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) z) z)))), .le⟩
def r4062 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 8 z z) z) z) z))) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z))) z) z) z))), .le⟩
def r4063 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z))) z) z)))), .le⟩
def r4064 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z))) z)) z) z)), .eq⟩
def r4065 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 26 z z) z) z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z)) z))), .le⟩
def r4066 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z))) z)))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z)) z))), .le⟩
def r4067 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 5 z z) z) z) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z)) z))), .le⟩
def r4068 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z))) z)))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z))) z)) z))), .le⟩
def r4069 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) z)))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) z))) z)), .le⟩
def r4070 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 8 z z) z) z) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z))) z)))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z)) z))), .le⟩
def r4071 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z))) z))) z)), .le⟩
def r4072 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 4 z z) z) z) z))) z)))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 4 z z) z) z) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) z)) z))), .eq⟩
def r4073 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)))) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z))) z))))), .eq⟩
def r4074 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z)) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 7 z z) z) z) z))) z))))), .le⟩
def r4075 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)))) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) z))))), .le⟩
def r4076 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 5 z z) z) z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z))) z))))), .le⟩
def r4077 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)))) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z))) z))))), .le⟩
def r4078 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z))) z))))), .le⟩
def r4079 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 8 z z) z) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)))) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z))) z))))), .le⟩
def r4080 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)))) z) z))), .le⟩
def r4081 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 4 z z) z) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 4 z z) z) z) z))) z))))), .eq⟩
def r4082 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 8 z z) z) z) z)))) z)) z)), .le⟩
def r4083 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z))))) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z)))), .le⟩
def r4084 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z)))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 5 z z) z) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z)))), .le⟩
def r4085 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)))) z)))), .le⟩
def r4086 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)))) z)) z)), .le⟩
def r4087 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 8 z z) z) z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) z)))), .le⟩
def r4088 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z))))) z) z)), .le⟩
def r4089 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 4 z z) z) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z)))) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 4 z z) z) z) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)))) z)))), .eq⟩
def r4090 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z))))) z))), .eq⟩
def r4091 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 26 z z) z) z) z))))) z))), .le⟩
def r4092 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) z) z) z) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))) z))), .le⟩
def r4093 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-8) z z) z) z) z)))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 5 z z) z) z) z)))))))), .le⟩
def r4094 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z) z) z) z) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)))))))), .le⟩
def r4095 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z)))))))), .le⟩
def r4096 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 8 z z) z) z) z)))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)))))))), .eq⟩
def r4097 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-2) z z) z) z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n (-6) z z) z) z) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 2 z z) z) z) z)))))))), .le⟩
def r4098 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z) z) z) z) z)), .eq⟩
def r4099 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) z))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 7 z z) z) z)) z) z) z) z) z) z)), .le⟩
def r4100 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) z) z))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) z) z))), .le⟩
def r4101 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) z) z))), .le⟩
def r4102 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z) z) z))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) z) z) z))), .le⟩
def r4103 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) z) z))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) z) z)) z)), .le⟩
def r4104 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 8 z z) z) z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z) z) z))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) z) z))), .eq⟩
def r4105 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z) z) z) z))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-6) z z) z) z)) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) z) z) z))), .le⟩
def r4106 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 8 z z) z) z)) z) z) z) z)))), .le⟩
def r4107 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z) z)))), .le⟩
def r4108 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z) z) z)))), .le⟩
def r4109 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) z) z)))), .le⟩
def r4110 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z) z) z)))), .le⟩
def r4111 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 8 z z) z) z)) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z) z) z)))), .eq⟩
def r4112 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-6) z z) z) z)) z) z) z) z)))), .le⟩
def r4113 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z) z))) z)), .eq⟩
def r4114 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z) z) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 26 z z) z) z)) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z))))), .le⟩
def r4115 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z)) z) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z))))), .le⟩
def r4116 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z))))), .le⟩
def r4117 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) z))))), .le⟩
def r4118 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z) z))) z)), .le⟩
def r4119 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 8 z z) z) z)) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z))))), .eq⟩
def r4120 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 8 z z) z) z)) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z) z))))), .le⟩
def r4121 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z)) z) z))), .eq⟩
def r4122 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z))) z) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 7 z z) z) z)) z) z)) z) z))), .le⟩
def r4123 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z))) z) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z) z))), .le⟩
def r4124 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) z) z)) z)))), .le⟩
def r4125 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z))) z) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z)) z)))), .le⟩
def r4126 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z)) z)))), .le⟩
def r4127 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 8 z z) z) z)) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z)) z)))), .eq⟩
def r4128 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 8 z z) z) z)) z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z)) z) z))), .le⟩
def r4129 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 8 z z) z) z)) z) z))) z) z)), .le⟩
def r4130 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z))))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z))) z))), .le⟩
def r4131 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z))) z))), .le⟩
def r4132 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z))))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z))) z))), .le⟩
def r4133 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z))))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z)))) z)), .le⟩
def r4134 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 8 z z) z) z)) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z))))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z))) z))), .eq⟩
def r4135 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 8 z z) z) z)) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z))))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z))) z))), .le⟩
def r4136 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z)))))), .eq⟩
def r4137 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 26 z z) z) z)) z) z)))))), .le⟩
def r4138 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z) z)))))), .le⟩
def r4139 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z)))))), .le⟩
def r4140 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z)) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z) z)))))), .le⟩
def r4141 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z) z)))))), .le⟩
def r4142 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 8 z z) z) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) z)))))), .eq⟩
def r4143 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 4 z z) z) z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 4 z z) z) z)) z) z)))))), .eq⟩
def r4144 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z)) z) z)) z)), .eq⟩
def r4145 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z)) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 7 z z) z) z)) z)) z) z)) z)), .le⟩
def r4146 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)) z)) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z)))), .le⟩
def r4147 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z)) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z)))), .le⟩
def r4148 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)) z) z)))), .le⟩
def r4149 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z)) z) z)) z)), .le⟩
def r4150 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 8 z z) z) z)) z)) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z) z)))), .eq⟩
def r4151 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 4 z z) z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z)) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 4 z z) z) z)) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) z) z)))), .eq⟩
def r4152 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 8 z z) z) z)) z)) z)) z))), .le⟩
def r4153 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z))) z) z) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z)) z))), .le⟩
def r4154 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) z)) z))))), .le⟩
def r4155 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z))) z) z) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) z))))), .le⟩
def r4156 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) z))))), .le⟩
def r4157 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 8 z z) z) z)) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)) z))))), .eq⟩
def r4158 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 4 z z) z) z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 4 z z) z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z)) z))))), .eq⟩
def r4159 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z))) z) z) z)), .eq⟩
def r4160 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 26 z z) z) z)) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) z) z))), .le⟩
def r4161 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z))) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) z) z))), .le⟩
def r4162 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) z) z))), .le⟩
def r4163 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z))) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z))) z) z))), .le⟩
def r4164 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z))) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z))) z)) z)), .eq⟩
def r4165 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z))) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-3) z z) z) z)) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) z) z))), .le⟩
def r4166 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z))) z)) z)), .le⟩
def r4167 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z))) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-6) z z) z) z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z))) z) z))), .le⟩
def r4168 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z))) z)))), .eq⟩
def r4169 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))))) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 7 z z) z) z)) z))) z)))), .le⟩
def r4170 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z))))) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))) z)))), .le⟩
def r4171 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 5 z z) z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z))) z)))), .le⟩
def r4172 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z))))) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z))) z)))), .le⟩
def r4173 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z))) z)))), .eq⟩
def r4174 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z))))) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-3) z z) z) z)) z))) z)))), .le⟩
def r4175 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z)))) z))), .le⟩
def r4176 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-6) z z) z) z)) z))) z)))), .le⟩
def r4177 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 8 z z) z) z)) z))))) z)), .le⟩
def r4178 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z) z) z) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))))))), .le⟩
def r4179 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-8) z z) z) z)) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 5 z z) z) z))) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 2 z z) z) z)) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))))))), .le⟩
def r4180 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z))))))), .le⟩
def r4181 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) z))))) z)), .eq⟩
def r4182 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z) z) z) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-3) z z) z) z)) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) z))))))), .le⟩
def r4183 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) z) z) z) z) z)), .le⟩
def r4184 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z))) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-6) z z) z) z)) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n (-2) z z) z) z)) z))))))), .le⟩
def r4185 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z) z) z) z))), .eq⟩
def r4186 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 26 z z) z) z))) z) z) z) z))), .le⟩
def r4187 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z) z)) z) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z) z))), .le⟩
def r4188 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z))) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 5 z z) z) z))) z) z) z)))), .le⟩
def r4189 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z) z)) z) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z) z) z)))), .le⟩
def r4190 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z) z) z)))), .eq⟩
def r4191 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z) z)) z) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-3) z z) z) z))) z) z) z) z))), .le⟩
def r4192 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) z) z) z)))), .le⟩
def r4193 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 8 z z) z) z))) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z) z) z) z))), .le⟩
def r4194 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z) z)) z) z)), .eq⟩
def r4195 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z)))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 7 z z) z) z))) z) z)) z) z)), .le⟩
def r4196 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z) z)))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z)) z))), .le⟩
def r4197 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z))) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 5 z z) z) z))) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z)) z))), .le⟩
def r4198 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z) z)))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z) z)) z))), .le⟩
def r4199 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z) z)))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z) z))) z)), .eq⟩
def r4200 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z) z)))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-3) z z) z) z))) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z)) z))), .le⟩
def r4201 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) z) z))) z)), .le⟩
def r4202 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 8 z z) z) z))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z) z)))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z)) z))), .le⟩
def r4203 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 8 z z) z) z))) z) z))))), .le⟩
def r4204 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z)) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z) z))))), .le⟩
def r4205 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z))) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 5 z z) z) z))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) z) z))))), .le⟩
def r4206 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z)) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z) z))))), .le⟩
def r4207 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z) z))))), .eq⟩
def r4208 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z)) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-3) z z) z) z))) z) z))))), .le⟩
def r4209 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) z)) z) z))), .le⟩
def r4210 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 8 z z) z) z))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z)) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z) z))))), .le⟩
def r4211 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z)) z)) z)), .eq⟩
def r4212 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z))) z) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 26 z z) z) z))) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z)))), .le⟩
def r4213 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z))) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z)))), .le⟩
def r4214 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z))) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 5 z z) z) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z)))), .le⟩
def r4215 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z)) z)))), .le⟩
def r4216 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z)) z)) z)), .eq⟩
def r4217 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z))) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-3) z z) z) z))) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)) z)))), .le⟩
def r4218 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) z))) z) z)), .le⟩
def r4219 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z))) z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z))) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z)) z)))), .eq⟩
def r4220 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) z))) z))), .eq⟩
def r4221 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) z) z) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 7 z z) z) z))) z))) z))), .le⟩
def r4222 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))) z) z) z) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z))) z))), .le⟩
def r4223 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z))) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 5 z z) z) z))) z)))))), .le⟩
def r4224 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z)))) z) z) z) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z)))))), .le⟩
def r4225 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z)))))), .eq⟩
def r4226 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z)))) z) z) z) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-3) z z) z) z))) z))) z))), .le⟩
def r4227 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) z)))))), .le⟩
def r4228 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z))) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) z))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))) z)))))), .eq⟩
def r4229 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 8 z z) z) z)))) z) z) z) z)), .le⟩
def r4230 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))) z) z))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) z) z))), .le⟩
def r4231 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z)))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 5 z z) z) z)))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) z) z))), .le⟩
def r4232 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z)))) z) z))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))) z) z) z))), .le⟩
def r4233 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z) z))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z) z)) z)), .eq⟩
def r4234 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z)))) z) z))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-3) z z) z) z)))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) z) z))), .le⟩
def r4235 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z)))) z) z)) z)), .le⟩
def r4236 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z)))) z) z))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z)))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z)))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z) z) z))), .eq⟩
def r4237 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z)))) z) z)))), .eq⟩
def r4238 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 26 z z) z) z)))) z) z)))), .le⟩
def r4239 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z) z)))), .le⟩
def r4240 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z)))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 5 z z) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z)))) z) z)))), .le⟩
def r4241 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z)))) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))) z) z)))), .le⟩
def r4242 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z) z)))), .eq⟩
def r4243 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z)))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z)))) z) z)))), .le⟩
def r4244 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-3) z z) z) z)))) z) z)))), .le⟩
def r4245 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z)))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-6) z z) z) z)))) z) z)))), .le⟩
def r4246 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z)))) z))) z)), .eq⟩
def r4247 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 7 z z) z) z)))) z))) z)), .le⟩
def r4248 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))))) z) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z))))), .le⟩
def r4249 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z)))) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 5 z z) z) z))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z)))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z))))), .le⟩
def r4250 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))) z))))), .le⟩
def r4251 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z))) z)), .eq⟩
def r4252 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z)))) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z)))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) z))))), .le⟩
def r4253 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-3) z z) z) z)))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) z))))), .le⟩
def r4254 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z))))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-6) z z) z) z)))) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))) z))))), .le⟩
def r4255 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 8 z z) z) z))))) z) z))), .le⟩
def r4256 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))))) z) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z) z))), .le⟩
def r4257 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z))))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 5 z z) z) z))))) z)))), .le⟩
def r4258 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z)))))) z) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))) z)))), .le⟩
def r4259 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))))) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))) z)))), .eq⟩
def r4260 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z)))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z))))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))))) z)))), .le⟩
def r4261 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z)))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-3) z z) z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))))) z)))), .le⟩
def r4262 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z)))))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-6) z z) z) z))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))))) z)))), .le⟩
def r4263 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z)))))) z) z)), .eq⟩
def r4264 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))))) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 26 z z) z) z)))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))))) z))), .le⟩
def r4265 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))))))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))))) z))), .le⟩
def r4266 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z)))))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z)))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 5 z z) z) z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))))) z))), .le⟩
def r4267 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z)))))))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))))) z))), .le⟩
def r4268 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z)))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))))))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))))) z)), .eq⟩
def r4269 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-8) z z) z) z)))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z)))))))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z)))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z)))))) z))), .le⟩
def r4270 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z)))))))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-3) z z) z) z)))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))))))) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))))) z))), .le⟩
def r4271 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 8 z z) z) z)))))) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z)))))))) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z)))))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))))) z))), .le⟩
def r4272 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))))))))), .eq⟩
def r4273 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z)) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 7 z z) z) z))))))))), .le⟩
def r4274 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))))))), .le⟩
def r4275 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-8) z z) z)) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 5 z z) z)) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 2 z z) z) z))))))))), .le⟩
def r4276 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z) z) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-2) z z) z) z))))))))), .le⟩
def r4277 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 1 z z) z) z))))))))), .eq⟩
def r4278 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-8) z z) z)) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 4 z z) z)) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 4 z z) z) z))))))))), .le⟩
def r4279 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-3) z z) z) z))))))))), .le⟩
def r4280 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 8 z z) z)) z) z) z) z) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z) z) z) z)) z) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))))))))), .le⟩
def r4281 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 8 z z) z)) z) z) z) z) z)) z)), .le⟩
def r4282 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z) z)) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z)))), .le⟩
def r4283 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-8) z z) z)) z) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 5 z z) z)) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z)))), .le⟩
def r4284 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z) z) z)))), .le⟩
def r4285 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) z) z)) z)), .eq⟩
def r4286 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 4 z z) z)) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-8) z z) z)) z) z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 4 z z) z)) z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) z) z)))), .le⟩
def r4287 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-3) z z) z)) z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z)))), .le⟩
def r4288 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 8 z z) z)) z) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z) z)))), .le⟩
def r4289 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z) z) z)) z))), .eq⟩
def r4290 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 26 z z) z)) z) z) z) z)) z))), .le⟩
def r4291 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z)) z) z) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z)) z))), .le⟩
def r4292 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-8) z z) z)) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 5 z z) z)) z) z) z) z))))), .le⟩
def r4293 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z) z)) z) z) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) z))))), .le⟩
def r4294 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) z))))), .eq⟩
def r4295 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 4 z z) z)) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-8) z z) z)) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 4 z z) z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z) z) z))))), .le⟩
def r4296 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-3) z z) z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z) z))))), .le⟩
def r4297 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 4 z z) z)) z) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-8) z z) z)) z) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 4 z z) z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z) z) z))))), .eq⟩
def r4298 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z) z)) z) z) z)), .eq⟩
def r4299 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 7 z z) z)) z) z) z)) z) z) z)), .le⟩
def r4300 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z)) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)) z) z))), .le⟩
def r4301 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-8) z z) z)) z) z) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 5 z z) z)) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)) z) z))), .le⟩
def r4302 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z) z)) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z)) z) z))), .le⟩
def r4303 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z)) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z)) z)) z)), .eq⟩
def r4304 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-8) z z) z)) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 4 z z) z)) z) z) z)) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 4 z z) z)) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z)) z) z))), .le⟩
def r4305 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z) z)) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-3) z z) z)) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)) z) z))), .le⟩
def r4306 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-8) z z) z)) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 4 z z) z)) z) z) z)) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 4 z z) z)) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z)) z) z))), .eq⟩
def r4307 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 8 z z) z)) z) z) z)) z)))), .le⟩
def r4308 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z)))) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z)) z)))), .le⟩
def r4309 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-8) z z) z)) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 5 z z) z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z) z)) z)))), .le⟩
def r4310 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z) z)))) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z)) z)))), .le⟩
def r4311 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z)) z)))), .eq⟩
def r4312 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-8) z z) z)) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 4 z z) z)) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 4 z z) z)) z) z) z)) z)))), .le⟩
def r4313 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-3) z z) z)) z) z) z)) z)))), .le⟩
def r4314 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-8) z z) z)) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 4 z z) z)) z) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 4 z z) z)) z) z) z)) z)))), .eq⟩
def r4315 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 13 z z) z)) z) z))) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))) z)) z)), .le⟩
def r4316 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-13) z z) z)) z) z))) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 20 z z) z)) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-7) z z) z)) z) z))) z) z))), .le⟩
def r4317 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))) z) z))), .le⟩
def r4318 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) (n (-4) (n (-4) z z) z))) z) (n 0 (n 0 z (n 0 (n 0 z (n (-4) z z)) (n 0 (n 0 (n 1 z z) z) z))) (n 0 (n 0 (n (-4) z z) z) z))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) (n 0 (n 0 (n 1 z z) z) z)) z) (n 0 z (n (-4) z z))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) (n 0 z (n 0 (n (-4) (n (-4) z z) z) (n 0 z (n 1 z z))))))) (n 0 (n 0 (n 0 (n 0 z (n (-4) z z)) (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) (n (-4) (n (-4) z z) z)))) (n 0 (n 0 z (n 0 (n (-4) (n (-4) z z) z) (n 0 z (n 1 z z)))) (n 0 z (n 0 (n 0 z (n (-4) z z)) (n 0 (n 0 (n 1 z z) z) z))))) (n 0 (n 0 (n 1 (n 0 (n (-4) z z) z) z) (n 0 (n 0 (n 0 z (n (-4) z z)) (n 0 (n 0 (n 1 z z) z) z)) z)) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) (n (-4) (n (-4) z z) z)) z) z)))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) (n (-4) z z) z) z)) (n 0 z (n 0 (n 0 z (n (-4) z z)) (n 0 (n 0 (n 1 z z) z) z)))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) (n (-4) (n (-4) z z) z))) (n 0 (n (-4) z z) z))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) (n (-4) (n (-4) z z) z)) z) z) (n 1 (n 0 (n 0 (n 0 z (n (-4) z z)) (n 0 (n 0 (n 1 z z) z) z)) z) (n 0 z (n (-4) z z))))) (n (-4) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) (n 0 z (n (-4) z z))) z) (n 0 z (n 0 (n (-4) (n (-4) z z) z) (n 0 z (n 1 z z))))) (n 0 (n 0 z (n (-4) z z)) (n 0 z (n 0 (n 0 (n 0 (n 1 z z) z) z) (n (-4) (n (-4) z z) z))))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) (n (-4) (n (-4) z z) z)) z)) (n 0 (n 1 (n 0 (n (-4) z z) z) z) (n 0 (n 0 (n 0 z (n (-4) z z)) (n 0 (n 0 (n 1 z z) z) z)) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 (n 1 z z) z))) (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z)))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) z)) (n 0 (n 0 (n 1 z z) z) z))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) z) z) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z) (n 0 z (n 0 (n 1 (n 1 z z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) (n 1 z z)) (n 0 z (n 0 z (n 1 (n 1 z z) (n (-4) z z))))) (n 0 (n 0 z (n 0 (n 1 (n 1 z z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) z)))) (n 0 (n 0 (n (-4) (n 0 (n 1 z z) z) z) (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) z) z)) (n 0 (n 0 (n 0 z (n 1 (n 1 z z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 (n 1 z z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) z))) (n 0 (n 0 z (n 0 z (n 1 (n 1 z z) (n (-4) z z)))) (n 0 (n 1 z z) (n 0 z (n 0 (n 0 (n (-4) z z) z) z))))) (n 0 (n 0 (n 0 (n 0 z (n 1 (n 1 z z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) z)) z)) (n (-4) (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) z) z) (n 0 z (n 1 z z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-4) z z) z) (n 1 z z))) z) (n 0 z (n 0 (n 1 (n 1 z z) z) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-4) z z) z)) z) (n 1 z z)) (n 0 z (n 0 z (n 1 (n 1 z z) (n (-4) z z)))))) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n (-4) z z) z) z))) (n 0 (n 0 z (n 1 (n 1 z z) z)) z)) (n 0 (n (-4) (n 0 (n 1 z z) z) z) (n 0 (n 0 (n 0 (n 0 (n (-4) z z) z) (n 1 z z)) z) z))))))), .le⟩
def r4319 : Row := ⟨(n 0 (n 0 z (n (-1) z (n 32 z z))) (n 0 (n (-16) z z) z)), .le⟩
def r4320 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) (n 0 z (n 0 (n 1 z z) (n 1 z z)))) (n 0 (n 0 (n 0 (n 1 z z) (n 1 (n 1 z z) z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 1 z z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 z (n 1 z z)) z)) (n 0 (n 0 (n 0 (n 1 z z) (n 0 (n 1 z z) z)) (n 0 z (n 1 z z))) (n 0 z (n 0 (n 1 z z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 (n 0 (n 1 z z) z) z)) (n 0 (n 0 (n 0 (n 1 z z) (n 0 (n 1 z z) z)) (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 z (n 1 z z)) z))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) (n 0 z (n 1 z z))) (n 0 z (n 0 (n 1 z z) z))) (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 1 z z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 1 z z) (n 0 (n 1 z z) z)) z) (n 0 z (n 0 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 1 z z) z) z)) (n 0 (n 0 (n 0 (n 1 z z) z) (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 z (n 1 z z)) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) (n 0 z (n 0 (n 1 z z) z))) (n 0 (n 0 (n 0 (n 1 z z) (n 1 (n 1 z z) z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 1 z z) z) z))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 z (n 1 z z)) z)) (n 0 (n 0 (n 0 (n 1 z z) z) (n 0 z (n 1 z z))) (n 0 z (n 0 (n 1 z z) z))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 (n 0 (n 1 z z) z) (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 1 z z) (n 0 (n 1 z z) z)) (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 z (n 1 z z)) z))) (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) (n 0 z (n 0 (n 1 z z) z))) (n 0 (n 0 (n 0 (n 1 z z) (n 1 (n 1 z z) z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 1 z z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) (n 0 (n 0 z (n 1 z z)) z)) (n 0 (n 0 (n 0 (n 1 z z) (n 0 (n 1 z z) z)) (n 0 z (n 1 z z))) (n 0 z (n 0 (n 1 z z) z)))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 1 z z) z) z)) (n 0 (n 0 z (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 z (n 1 z z)) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 1 z z))) (n 0 z (n 0 (n 1 z z) (n 1 z z)))) (n 0 (n 0 (n 0 (n 1 z z) (n 1 (n 1 z z) z)) z) (n 0 (n 0 (n 1 z z) z) z))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 z (n 1 z z)) z)) (n 0 (n 0 (n 0 (n 1 z z) (n 0 (n 1 z z) z)) (n 0 z (n 1 z z))) (n 0 z (n 0 (n 1 z z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 1 z z) z) z)) (n 0 (n 0 (n 0 (n 1 z z) (n 0 (n 1 z z) z)) (n 0 (n 1 z z) (n 1 z z))) (n 0 (n 0 z (n 1 z z)) z))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) (n 0 (n 1 z z) z)) (n 0 z (n 1 z z))) (n 0 z (n 0 (n 1 z z) z))) (n 0 (n 0 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 1 z z) z) z))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) (n 0 (n 1 z z) z)) (n 0 z (n 1 z z))) (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 (n 0 (n 0 (n 1 z z) (n 0 (n 1 z z) z)) (n 0 (n 0 (n 1 z z) z) (n 1 z z))) (n 0 z (n 0 z (n 1 z z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) (n 0 z (n 0 (n 0 (n 1 z z) z) z))) (n 0 (n 0 (n 0 (n 1 z z) (n 0 (n 1 z z) z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) (n 0 (n 0 (n 1 z z) z) (n 1 z z))) (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 1 z z))) (n 0 z (n 0 (n 0 (n 1 z z) z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 1 z z) (n 0 (n 1 z z) z)) (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 z (n 1 z z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 1 z z))) (n 0 z (n 0 (n 0 (n 1 z z) z) z))) (n 0 (n 0 (n 0 (n 1 z z) z) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) (n 1 z z))) (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) (n 0 (n 1 z z) z)) (n 0 z (n 1 z z))) (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) (n 0 (n 1 z z) z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) (n 1 z z))) (n 0 z (n 0 z (n 1 z z)))))))) (n 0 (n (-1) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) (n 0 z (n 0 (n 0 (n 1 z z) z) (n 1 z z)))) (n 0 (n 0 (n 0 (n 1 z z) (n 0 (n 1 z z) z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) (n 1 z z))) (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) z) (n 0 z (n 1 z z))) (n 0 z (n 0 (n 0 (n 1 z z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 (n 0 (n 0 (n 1 z z) (n 0 (n 1 z z) z)) (n 0 (n 0 (n 1 z z) z) (n 1 z z))) (n 0 z (n 0 z (n 1 z z))))) (n 0 (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) z) (n 0 z (n 1 z z))) (n 0 z (n 0 (n 0 (n 1 z z) z) z))) (n 0 (n 0 z (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) (n 0 (n 1 z z) z)) (n 0 z (n 1 z z))) (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) (n 0 (n 1 z z) z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) (n 1 z z))) (n 0 z (n 0 z (n 1 z z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 1 z z))) (n 0 z (n 0 (n 0 (n 1 z z) z) z))) (n 0 (n 0 (n 0 (n 1 z z) (n 0 (n 1 z z) z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) (n 0 (n 1 z z) z)) (n 0 (n 0 (n 1 z z) z) (n 1 z z))) (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 1 z z))) (n 0 z (n 0 (n 0 (n 1 z z) z) z))))))))), .le⟩
def r4321 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) (n 0 z (n 1 z z))) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) (n 0 z (n 1 z z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) (n 0 z (n 1 z z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) (n 0 z (n 1 z z))) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) (n 0 z (n 1 z z))) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 1 z z))) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) (n 0 z (n 1 z z))) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) (n 0 z (n 1 z z))) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z) (n 0 (n 0 z (n 0 z (n 1 z z))) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) (n 0 (n 1 z z) z)) z) (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) (n 0 (n 0 (n 1 z z) z) (n 1 z z))) (n 0 z (n 0 z (n 1 z z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) (n 0 z (n 0 (n 0 (n 1 z z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 1 z z))) (n 0 z (n 0 (n 0 (n 1 z z) z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 z (n 1 z z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) (n 0 z (n 0 (n 0 (n 1 z z) z) z))) (n 0 (n 0 z (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) (n 0 (n 1 z z) z)) (n 0 z (n 1 z z))) (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) (n 1 z z))) (n 0 z (n 0 z (n 1 z z)))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) (n 0 z (n 0 (n 0 (n 1 z z) z) (n 1 z z)))) (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 1 z z))) (n 0 z (n 0 (n 0 (n 1 z z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) (n 0 (n 0 (n 1 z z) z) (n 1 z z))) (n 0 z (n 0 z (n 1 z z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) (n 0 z (n 0 (n 0 (n 1 z z) z) z))) (n 0 (n 0 z (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) (n 0 (n 1 z z) z)) z) (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) (n 0 (n 0 (n 1 z z) z) (n 1 z z))) (n 0 z (n 0 z (n 1 z z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) (n 0 z (n 0 (n 0 (n 1 z z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 1 z z))) (n 0 z (n 0 (n 0 (n 1 z z) z) z))))))))), .le⟩
def r4322 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 (n 1 z z) (n 0 z (n 1 z z))) (n 0 z (n 1 (n 1 z z) (n 1 z z)))) (n 0 (n 1 (n 0 (n 1 z z) (n 1 z z)) z) (n 0 (n 1 (n 1 z z) z) z))) (n 0 (n 0 (n 1 z (n 1 (n 1 z z) z)) (n 1 (n 0 z (n 1 z z)) z)) (n 0 (n 0 (n 1 (n 1 z z) z) (n 0 z (n 1 z z))) (n 0 z (n 1 (n 1 z z) z))))) (n 0 (n 0 (n 0 (n 1 (n 0 z (n 1 z z)) z) (n 0 (n 1 (n 1 z z) z) z)) (n 1 (n 0 (n 0 (n 1 z z) z) (n 1 (n 1 z z) (n 1 z z))) (n 1 (n 0 z (n 1 z z)) z))) (n 0 (n 0 (n 1 (n 1 (n 1 z z) z) z) (n 0 z (n 1 (n 1 z z) z))) (n 1 (n 1 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 1 (n 1 z z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 (n 1 z z) z)) (n 1 (n 0 z (n 1 z z)) (n 0 z (n 1 z z)))) (n 0 (n 1 (n 1 (n 1 z z) z) z) (n 0 z (n 1 (n 1 z z) z)))) (n 0 (n 0 (n 1 (n 0 z (n 1 z z)) z) (n 0 (n 1 (n 1 z z) z) z)) (n 0 (n 0 (n 0 (n 1 z z) z) (n 1 (n 1 z z) (n 1 z z))) (n 1 (n 0 z (n 1 z z)) z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) (n 0 z (n 1 (n 1 z z) z))) (n 1 (n 1 (n 0 (n 1 z z) (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 1 (n 1 z z) z) z))) (n 0 (n 0 (n 1 (n 0 (n 1 z z) z) (n 1 (n 1 z z) z)) (n 1 (n 0 z (n 1 z z)) z)) (n 0 (n 0 (n 1 (n 1 z z) z) (n 0 z (n 1 z z))) (n 0 z (n 0 (n 1 z z) z))))))) (n (-1) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 (n 1 (n 1 z z) z) (n 0 z (n 1 z z)))) (n 0 (n 1 (n 0 (n 1 z z) z) (n 1 (n 1 z z) z)) (n 1 (n 0 z (n 1 z z)) z))) (n 0 (n 0 (n 1 (n 1 z z) z) (n 0 z (n 1 (n 1 z z) z))) (n 0 (n 1 (n 0 (n 1 z z) (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 1 (n 1 z z) z) z)))) (n 0 (n 0 (n 0 (n 1 z (n 1 (n 1 z z) z)) (n 1 (n 0 z (n 1 z z)) z)) (n 0 (n 0 (n 1 (n 1 z z) z) (n 0 z (n 1 z z))) (n 0 z (n 1 (n 1 z z) z)))) (n 0 (n 0 (n 1 (n 0 (n 1 z z) (n 1 z z)) z) (n 0 (n 1 (n 1 z z) z) z)) (n 1 (n 0 z (n 1 (n 1 z z) (n 1 z z))) (n 1 (n 0 z (n 1 z z)) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) (n 0 z (n 1 z z))) (n 0 z (n 1 (n 1 z z) (n 1 z z)))) (n 1 (n 1 (n 0 (n 1 z z) (n 1 z z)) z) (n 0 (n 1 (n 1 z z) z) z))) (n 0 (n 0 (n 1 (n 0 (n 1 z z) z) (n 1 (n 1 z z) z)) (n 1 (n 0 z (n 1 z z)) z)) (n 1 (n 0 (n 1 (n 1 z z) z) (n 0 z (n 1 z z))) (n 0 z (n 1 (n 1 z z) z))))) (n 0 (n 0 (n 0 (n 1 (n 0 z (n 1 z z)) z) (n 0 (n 1 (n 1 z z) z) z)) (n 1 (n 0 (n 0 (n 1 z z) z) (n 1 (n 1 z z) (n 1 z z))) (n 1 (n 0 z (n 1 z z)) z))) (n 0 (n 0 (n 1 (n 1 (n 1 z z) z) z) (n 0 z (n 1 (n 1 z z) z))) (n 1 (n 1 (n 0 z (n 1 z z)) (n 0 z (n 1 z z))) (n 0 (n 1 (n 1 z z) z) z))))))) (n 0 (n (-8) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 1 (n 0 (n 1 (n 1 z z) z) z) z) (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) (n 0 (n 0 (n 1 (n 0 z (n 0 (n 1 z z) z)) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 1 (n 0 (n 0 (n 1 z z) z) (n 0 (n 0 (n 1 z z) z) (n 1 z z))) (n 0 z (n 0 z (n 1 z z)))))) (n 0 (n 0 (n 0 (n 1 (n 0 (n 0 (n 1 z z) z) z) z) (n 0 z (n 0 (n 0 (n 1 z z) z) z))) (n 1 (n 0 (n 0 (n 1 z z) z) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) (n 0 (n 0 (n 1 (n 0 (n 1 z z) z) (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 1 z z))) (n 0 z (n 0 (n 0 (n 1 z z) z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 1 z z)))) (n 0 (n 1 (n 0 (n 1 z z) z) (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 z (n 1 z z))))) (n 0 (n 0 (n 1 (n 0 (n 0 (n 1 z z) z) z) z) (n 0 z (n 0 (n 0 (n 1 z z) z) z))) (n 1 (n 0 (n 0 (n 1 z z) z) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)))) (n 0 (n 0 (n 0 (n 1 z (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) z) (n 0 z (n 1 z z))) (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) (n 0 (n 0 (n 1 (n 0 (n 1 z z) z) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) (n 1 z z))) (n 0 z (n 0 z (n 1 z z)))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 (n 0 (n 0 (n 1 z z) z) z) z) (n 0 z (n 0 (n 0 (n 1 z z) z) (n 1 z z)))) (n 0 (n 1 (n 0 (n 1 z z) z) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) (n 0 (n 0 (n 1 z (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 z (n 1 z z)))) (n 1 (n 0 (n 0 (n 1 (n 1 z z) z) z) (n 0 z (n 1 z z))) (n 0 z (n 0 (n 0 (n 1 z z) z) z))))) (n 0 (n 0 (n 0 (n 1 (n 0 z (n 0 (n 1 z z) z)) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 (n 0 (n 0 (n 1 z z) z) (n 0 (n 0 (n 1 z z) z) (n 1 z z))) (n 0 z (n 0 z (n 1 z z))))) (n 0 (n 0 (n 1 (n 0 (n 1 (n 1 z z) z) z) z) (n 0 z (n 0 (n 0 (n 1 z z) z) z))) (n 1 (n 0 z (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) z) z) (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) (n 0 (n 0 (n 1 (n 0 (n 1 z z) (n 0 (n 1 z z) z)) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) (n 1 z z))) (n 0 z (n 0 z (n 1 z z)))))) (n 0 (n 0 (n 0 (n 1 (n 0 (n 0 (n 1 z z) z) z) z) (n 0 z (n 0 (n 0 (n 1 z z) z) z))) (n 0 (n 0 (n 0 (n 1 z z) z) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) (n 0 (n 0 (n 1 (n 0 (n 1 z z) z) (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 1 z z))) (n 0 z (n 0 (n 0 (n 1 z z) z) z))))))))), .le⟩
def r4323 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) (n 0 z (n (-1) z z))) (n 0 z (n (-1) (n (-1) z z) (n (-1) z z)))) (n 0 (n (-1) (n 0 (n (-1) z z) (n (-1) z z)) z) (n 0 (n (-1) (n (-1) z z) z) z))) (n 0 (n 0 (n (-1) z (n (-1) (n (-1) z z) z)) (n (-1) (n 0 z (n (-1) z z)) z)) (n 0 (n 0 (n (-1) (n (-1) z z) z) (n 0 z (n (-1) z z))) (n 0 z (n (-1) (n (-1) z z) z))))) (n 0 (n 0 (n 0 (n (-1) (n 0 z (n (-1) z z)) z) (n 0 (n (-1) (n (-1) z z) z) z)) (n 0 (n 0 (n 0 (n (-1) z z) z) (n (-1) (n (-1) z z) (n (-1) z z))) (n (-1) (n 0 z (n (-1) z z)) z))) (n 0 (n 0 (n (-1) (n (-1) (n (-1) z z) z) z) (n 0 z (n (-1) (n (-1) z z) z))) (n 0 (n (-1) (n 0 z (n (-1) (n 1 z z) z)) (n 0 z (n (-1) z z))) (n 0 (n (-1) (n (-1) z z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) (n (-1) z z) z)) (n (-1) (n 0 z (n (-1) z z)) (n 0 z (n (-1) z z)))) (n 0 (n (-1) (n (-1) (n (-1) z z) z) z) (n 0 z (n (-1) (n (-1) z z) z)))) (n 0 (n 0 (n (-1) (n 0 z (n (-1) z z)) z) (n 0 (n (-1) (n (-1) z z) z) z)) (n 0 (n 0 (n 0 (n (-1) z z) z) (n (-1) (n (-1) z z) (n (-1) z z))) (n (-1) (n 0 z (n (-1) z z)) z)))) (n 0 (n 0 (n 0 (n (-1) (n (-1) z z) z) (n 0 z (n (-1) (n (-1) z z) z))) (n 0 (n (-1) (n 0 (n (-1) z z) (n (-1) z z)) (n 0 z (n (-1) z z))) (n 0 (n (-1) (n (-1) z z) z) z))) (n 0 (n 0 (n (-1) (n 0 (n (-1) z z) z) (n (-1) (n (-1) z z) z)) (n (-1) (n 0 z (n (-1) z z)) z)) (n 0 (n 0 (n (-1) (n (-1) z z) z) (n 0 z (n (-1) z z))) (n 0 z (n 0 (n (-1) z z) z))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n (-1) z z)) z) (n 0 (n (-1) (n (-1) z z) z) (n 0 z (n (-1) z z)))) (n 0 (n (-1) (n 0 (n (-1) z z) z) (n (-1) (n (-1) z z) z)) (n (-1) (n 0 z (n (-1) z z)) z))) (n 0 (n 0 (n (-1) (n (-1) z z) z) (n 0 z (n (-1) (n (-1) z z) z))) (n 0 (n (-1) (n 0 (n (-1) z z) (n (-1) z z)) (n 0 z (n (-1) z z))) (n 0 (n (-1) (n (-1) z z) z) z)))) (n 0 (n 0 (n 0 (n (-1) z (n (-1) (n (-1) z z) z)) (n (-1) (n 0 z (n (-1) z z)) z)) (n 0 (n 0 (n (-1) (n (-1) z z) z) (n 0 z (n (-1) z z))) (n 0 z (n (-1) (n (-1) z z) z)))) (n 0 (n 0 (n (-1) (n 0 (n (-1) z z) (n (-1) z z)) z) (n 0 (n (-1) (n (-1) z z) z) z)) (n 0 (n 0 z (n (-1) (n (-1) z z) (n (-1) z z))) (n (-1) (n 0 z (n (-1) z z)) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) (n 0 z (n (-1) z z))) (n 0 z (n (-1) (n (-1) z z) (n (-1) z z)))) (n 0 (n (-1) (n 0 (n (-1) z z) (n (-1) z z)) z) (n 0 (n (-1) (n (-1) z z) z) z))) (n 0 (n 0 (n (-1) (n 0 (n (-1) z z) z) (n (-1) (n (-1) z z) z)) (n (-1) (n 0 z (n (-1) z z)) z)) (n 0 (n 0 (n (-1) (n (-1) z z) z) (n 0 z (n (-1) z z))) (n 0 z (n (-1) (n (-1) z z) z))))) (n 0 (n 0 (n 0 (n (-1) (n 0 z (n (-1) z z)) z) (n 0 (n (-1) (n (-1) z z) z) z)) (n 0 (n 0 (n 0 (n (-1) z z) z) (n (-1) (n (-1) z z) (n (-1) z z))) (n (-1) (n 0 z (n (-1) z z)) z))) (n 0 (n 0 (n (-1) (n (-1) (n (-1) z z) z) z) (n 0 z (n (-1) (n (-1) z z) z))) (n 0 (n (-1) (n 0 z (n (-1) z z)) (n 0 z (n (-1) z z))) (n 0 (n (-1) (n (-1) z z) z) z))))))) (n 0 (n 0 (n (-1) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) (n 0 z (n 0 z (n (-1) z z)))) (n 0 (n (-1) (n 0 (n (-1) (n (-1) z z) z) z) z) (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) (n 0 (n 0 (n (-1) (n 0 z (n 0 (n (-1) z z) z)) z) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) (n 0 (n 0 (n 0 (n (-1) z z) z) (n 0 (n 0 (n (-1) z z) z) (n (-1) z z))) (n 0 z (n 0 z (n (-1) z z)))))) (n 0 (n 0 (n 0 (n (-1) (n 0 (n 0 (n (-1) z z) z) z) z) (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) (n 0 (n 0 (n 0 (n (-1) z z) z) (n 0 z (n (-1) z z))) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) (n 0 (n 0 (n (-1) (n 0 (n (-1) z z) z) (n 0 (n 0 (n (-1) z z) z) z)) (n 0 z (n 0 z (n (-1) z z)))) (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 z (n (-1) z z))) (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 z (n (-1) z z)))) (n 0 (n (-1) (n 0 (n (-1) z z) z) (n 0 (n 0 (n (-1) z z) z) z)) (n 0 z (n 0 z (n (-1) z z))))) (n 0 (n 0 (n (-1) (n 0 (n 0 (n (-1) z z) z) z) z) (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) (n 0 (n 0 (n 0 (n (-1) z z) z) (n 0 z (n (-1) z z))) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) (n 0 (n 0 (n 0 (n (-1) z (n 0 (n 0 (n (-1) z z) z) z)) (n 0 z (n 0 z (n (-1) z z)))) (n 0 (n 0 (n 0 (n (-1) (n (-1) z z) z) z) (n 0 z (n (-1) z z))) (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) (n 0 (n 0 (n (-1) (n 0 (n (-1) z z) z) z) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) (n (-1) z z))) (n 0 z (n 0 z (n (-1) z z)))))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) (n 0 z (n 0 (n 0 (n (-1) z z) z) (n (-1) z z)))) (n 0 (n (-1) (n 0 (n (-1) z z) z) z) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) (n 0 (n 0 (n (-1) z (n 0 (n 0 (n (-1) z z) z) z)) (n 0 z (n 0 z (n (-1) z z)))) (n 0 (n 0 (n 0 (n (-1) (n (-1) z z) z) z) (n 0 z (n (-1) z z))) (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) (n 0 (n 0 (n 0 (n (-1) (n 0 z (n 0 (n (-1) z z) z)) z) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) (n 0 (n 0 (n 0 (n (-1) z z) z) (n 0 (n 0 (n (-1) z z) z) (n (-1) z z))) (n 0 z (n 0 z (n (-1) z z))))) (n 0 (n 0 (n (-1) (n 0 (n (-1) (n (-1) z z) z) z) z) (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) (n 0 (n 0 z (n 0 z (n (-1) z z))) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) (n 0 z (n 0 z (n (-1) z z)))) (n 0 (n 0 (n 0 (n (-1) (n (-1) z z) z) z) z) (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) (n 0 (n 0 (n (-1) (n 0 (n (-1) z z) (n 0 (n (-1) z z) z)) z) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) (n (-1) z z))) (n 0 z (n 0 z (n (-1) z z)))))) (n 0 (n 0 (n 0 (n (-1) (n 0 (n 0 (n (-1) z z) z) z) z) (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) (n 0 (n 0 (n 0 (n (-1) z z) z) (n 0 z (n (-1) z z))) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) (n 0 (n 0 (n (-1) (n 0 (n (-1) z z) z) (n 0 (n 0 (n (-1) z z) z) z)) (n 0 z (n 0 z (n (-1) z z)))) (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 z (n (-1) z z))) (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))))))), .le⟩
def r4324 : Row := ⟨(n 16 (n 0 z (n (-1) z z)) z), .le⟩
def r4325 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n (-23) (n (-4) (n 0 (n (-31) (n 0 (n (-11) z z) z) (n (-1) (n (-1) z z) z)) (n (-1) (n 0 z (n (-1) z z)) (n 0 z (n (-3) z z)))) (n (-1) (n (-3) (n (-1) (n (-20) z z) (n 0 (n (-9) z z) z)) (n 0 z (n (-32) z z))) (n 0 z (n (-1) (n (-1) z z) z)))) (n (-1) (n 0 (n (-14) (n 0 (n (-35) z z) (n (-1) z z)) (n 0 z (n (-9) z z))) (n 0 (n (-1) (n (-1) z z) z) z)) (n (-16) (n 0 (n 0 (n (-3) z z) (n 0 (n (-33) z z) z)) (n (-1) (n (-1) z z) (n (-15) z z))) (n (-1) (n 0 z (n (-1) z z)) z)))) (n (-18) (n (-12) (n (-1) (n (-23) (n (-1) (n (-20) z z) z) (n 0 z (n (-1) z z))) (n 0 z (n (-1) (n (-1) z z) z))) (n (-6) (n (-1) (n 0 (n (-16) z z) (n (-1) (n (-20) z z) z)) (n 0 z (n (-24) z z))) (n 0 (n (-1) (n (-1) z z) z) z))) (n 0 (n 0 (n (-6) (n 0 (n (-20) z z) z) (n (-1) (n (-1) z z) (n (-21) z z))) (n (-1) (n 0 z (n (-1) z z)) z)) (n (-23) (n 0 (n (-1) (n (-1) z z) z) (n 0 z (n (-7) z z))) (n 0 z (n (-1) (n (-1) z z) z)))))) (n 0 (n (-12) (n (-16) (n 0 (n (-1) (n 0 (n (-16) z z) (n (-1) z z)) z) (n 0 (n (-1) (n (-1) z z) z) (n 0 z (n (-2) z z)))) (n (-3) (n (-1) (n 0 (n (-12) z z) (n 0 (n (-13) z z) z)) (n (-1) (n (-1) z z) (n (-1) z z))) (n (-1) (n 0 z (n (-1) z z)) z))) (n 0 (n (-1) (n (-9) (n (-1) z z) (n 0 z (n (-13) z z))) (n 0 z (n (-1) (n (-1) z z) z))) (n (-20) (n (-1) (n 0 (n (-3) z z) (n (-1) z z)) (n 0 z (n (-10) z z))) (n 0 (n (-1) (n (-1) z z) z) z)))) (n (-11) (n (-8) (n 0 (n (-19) (n 0 (n (-30) z z) z) (n (-1) (n (-1) z z) (n (-2) z z))) (n (-1) (n 0 z (n (-1) z z)) z)) (n (-9) (n 0 (n (-1) (n (-3) z z) (n 0 (n (-28) z z) z)) (n 0 z (n (-20) z z))) (n 0 z (n (-1) (n (-1) z z) z)))) (n (-1) (n 0 (n 0 (n 0 (n (-9) z z) (n (-1) z z)) (n 0 z (n (-25) z z))) (n 0 (n (-1) (n (-1) z z) z) z)) (n (-29) (n 0 z (n (-1) (n (-1) z z) (n (-3) z z))) (n (-1) (n 0 z (n (-1) z z)) (n (-4) z z))))))) (n 0 (n (-1) (n (-10) (n (-8) (n (-1) (n (-36) (n (-1) (n (-12) z z) z) (n 0 z (n (-1) z z))) (n 0 z (n (-1) (n (-1) z z) z))) (n 0 (n (-2) (n 0 (n (-8) z z) (n (-1) (n (-12) z z) z)) (n 0 z (n (-33) z z))) (n 0 (n (-1) (n (-1) z z) z) z))) (n 0 (n 0 (n (-5) z (n (-1) (n (-1) z z) (n (-12) z z))) (n (-1) (n 0 z (n (-1) z z)) z)) (n (-18) (n 0 (n (-1) z z) (n 0 z (n (-6) z z))) (n 0 z (n (-1) (n (-1) z z) z))))) (n (-7) (n (-1) (n 0 (n (-15) (n 0 (n (-27) z z) (n (-1) z z)) z) (n 0 (n (-1) (n (-1) z z) z) z)) (n (-9) (n 0 (n 0 (n (-4) z z) (n 0 (n (-21) z z) z)) (n (-1) (n (-1) z z) (n (-16) z z))) (n (-1) (n 0 z (n (-1) z z)) z))) (n 0 (n (-1) (n (-1) (n (-1) (n (-23) z z) z) (n 0 z (n (-24) z z))) (n 0 z (n (-1) (n (-1) z z) z))) (n (-26) (n (-1) (n 0 z (n (-1) z z)) z) (n 0 (n (-1) (n (-1) z z) z) z))))) (n 0 (n (-14) (n (-1) (n 0 (n 0 (n 0 (n (-19) z z) z) (n (-1) (n (-1) z z) z)) (n (-1) (n 0 z (n (-1) z z)) (n 0 z (n (-4) z z)))) (n (-3) (n 0 (n (-1) (n (-5) z z) (n 0 (n (-17) z z) z)) z) (n 0 z (n (-1) (n (-1) z z) z)))) (n (-1) (n 0 (n (-2) (n 0 (n (-24) z z) (n (-1) z z)) (n 0 z (n (-17) z z))) (n 0 (n (-1) (n (-1) z z) z) z)) (n (-21) (n 0 (n 0 z (n 0 (n (-1) z z) z)) (n (-1) (n (-1) z z) (n (-3) z z))) (n (-1) (n 0 z (n (-1) z z)) z)))) (n (-15) (n 0 (n (-1) (n (-10) (n (-1) (n (-32) z z) z) (n 0 z (n (-5) z z))) (n 0 z (n (-1) (n (-1) z z) z))) (n (-11) (n (-1) (n 0 z (n (-1) (n (-31) z z) z)) (n 0 z (n (-11) z z))) (n 0 (n (-1) (n (-1) z z) z) z))) (n 0 (n 0 (n (-11) (n 0 (n (-13) z z) (n 0 (n (-5) z z) z)) (n (-1) (n (-1) z z) (n (-29) z z))) (n (-1) (n 0 z (n (-1) z z)) z)) (n (-29) (n 0 (n (-1) (n (-1) z z) z) z) (n 0 z (n (-8) (n (-1) z z) z)))))))) (n 1 (n 0 (n 0 (n (-24) (n (-6) (n 0 (n (-35) (n 0 (n (-12) z z) (n 0 (n (-1) z z) z)) z) (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 z (n (-8) z z)))) (n 0 (n 0 (n 0 (n (-6) z z) (n 0 (n (-11) z z) z)) (n 0 (n 0 (n (-1) z z) z) (n (-33) z z))) (n 0 z (n 0 z (n (-1) z z))))) (n 0 (n 0 (n (-19) (n 0 (n (-36) (n (-1) z z) z) z) (n 0 z (n (-11) z z))) (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) (n (-15) (n 0 (n 0 (n (-8) z z) (n 0 (n (-33) z z) z)) (n 0 z (n (-20) z z))) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) (n (-20) (n 0 (n 0 (n (-13) (n 0 (n (-24) z z) z) (n 0 (n 0 (n (-1) z z) z) z)) (n 0 z (n 0 z (n (-1) z z)))) (n (-7) (n 0 (n 0 (n (-2) (n (-1) z z) z) (n 0 (n (-21) z z) z)) (n 0 z (n (-14) z z))) (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) (n 0 (n 0 (n (-15) (n 0 (n (-22) z z) (n 0 (n (-1) z z) z)) (n 0 z (n (-23) z z))) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) (n (-26) (n 0 z (n 0 (n 0 (n (-1) z z) z) (n (-16) z z))) (n 0 z (n 0 z (n (-1) z z))))))) (n 0 (n (-13) (n 0 (n 0 (n 0 (n 0 (n (-18) (n (-1) z z) z) z) z) (n 0 z (n 0 (n 0 (n (-1) z z) z) (n (-3) z z)))) (n (-4) (n (-3) (n 0 (n (-3) z z) (n 0 (n (-16) z z) z)) z) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) (n 0 (n 0 (n (-11) z (n 0 (n 0 (n (-1) z z) z) (n (-16) z z))) (n 0 z (n 0 z (n (-1) z z)))) (n (-20) (n 0 (n 0 (n (-4) (n (-1) z z) z) z) (n 0 z (n (-12) z z))) (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) (n (-13) (n 0 (n 0 (n (-8) (n 0 (n (-31) z z) (n 0 (n (-1) z z) z)) (n 0 z (n (-3) z z))) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) (n (-12) (n 0 (n 0 (n (-12) z z) (n 0 (n (-29) z z) z)) (n 0 (n 0 (n (-1) z z) z) (n (-9) z z))) (n 0 z (n 0 z (n (-1) z z))))) (n 0 (n 0 (n (-2) (n 0 (n (-11) (n (-1) z z) z) (n 0 (n (-1) z z) z)) (n 0 z (n (-28) z z))) (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) (n (-30) (n 0 z (n 0 z (n (-12) z z))) (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n (-7) z z))))))) (n 0 (n 0 (n (-11) (n (-3) (n 0 (n (-35) (n 0 (n (-15) z z) z) (n 0 (n 0 (n (-1) z z) z) z)) (n 0 z (n 0 z (n (-1) z z)))) (n 0 (n (-7) (n 0 (n (-10) (n (-1) z z) z) (n 0 (n (-13) z z) z)) z) (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) (n 0 (n 0 (n (-7) (n 0 (n (-1) z z) (n 0 (n (-1) z z) z)) (n 0 z (n (-13) z z))) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) (n (-17) (n 0 (n 0 (n (-1) z z) (n 0 (n (-1) z z) z)) (n 0 (n 0 (n (-1) z z) z) (n (-8) z z))) (n 0 z (n 0 z (n (-1) z z)))))) (n (-9) (n (-3) (n 0 (n (-17) (n 0 (n (-28) (n (-1) z z) z) z) z) (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) (n (-10) (n 0 (n 0 (n (-1) z z) (n 0 (n (-25) z z) z)) (n 0 z (n (-18) z z))) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) (n 0 (n 0 (n (-3) (n 0 (n (-24) z z) z) (n 0 (n 0 (n (-1) z z) z) (n (-25) z z))) (n 0 z (n 0 z (n (-1) z z)))) (n (-27) (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 z (n (-1) z z))) (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))))) (n (-21) (n (-16) (n (-3) (n 0 (n 0 (n 0 (n (-20) z z) (n 0 (n (-1) z z) z)) z) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) (n (-6) (n 0 (n 0 (n (-7) z z) (n 0 (n (-19) z z) z)) (n 0 (n 0 (n (-1) z z) z) (n (-1) z z))) (n 0 z (n 0 z (n (-1) z z))))) (n 0 (n 0 (n (-4) (n 0 (n (-18) (n (-1) z z) z) z) (n 0 z (n (-20) z z))) (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) (n (-24) (n 0 z (n 0 z (n (-5) z z))) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) (n (-20) (n 0 (n 0 (n (-12) (n 0 (n (-32) z z) z) (n 0 (n 0 (n (-1) z z) z) (n (-8) z z))) (n 0 z (n 0 z (n (-1) z z)))) (n (-15) (n 0 (n 0 (n (-1) (n (-1) z z) z) (n 0 (n (-32) z z) z)) (n 0 z (n (-13) z z))) (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) (n 0 (n 0 (n (-1) (n 0 (n (-15) z z) (n 0 (n (-8) z z) z)) (n 0 z (n (-31) z z))) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) (n (-32) (n 0 z (n 0 (n 0 (n (-1) z z) z) (n (-1) z z))) (n 0 z (n (-10) z (n (-1) z z)))))))))), .eq⟩
def r4326 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 23 (n 4 (n 0 (n 31 z z) z) (n 1 z z)) (n 1 z (n 16 z z))) (n 18 (n 12 (n 1 z z) (n 6 z z)) (n 0 z (n 23 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)))) (n 0 (n 12 (n 16 (n 0 (n 1 z z) z) (n 3 z z)) (n 0 (n 1 z z) (n 20 z z))) (n 11 (n 8 z (n 9 z z)) (n 1 z (n 29 z z))))) (n 0 (n 0 (n 10 (n 8 (n 1 (n 36 z z) z) z) (n 0 z (n 18 z z))) (n 7 (n 1 z (n 9 z z)) (n 0 (n 1 z z) (n 26 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)))) (n 0 (n 14 (n 1 z (n 3 z z)) (n 1 z (n 21 z z))) (n 15 (n 0 (n 1 z z) (n 11 z z)) (n 0 z (n 29 z z)))))) (n (-1) (n 0 (n 0 (n 24 (n 6 (n 0 (n 35 z z) z) z) (n 0 z (n 15 z z))) (n 20 (n 0 z (n 7 z z)) (n 0 z (n 26 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)))) (n 0 (n 13 (n 0 z (n 4 z z)) (n 0 z (n 20 z z))) (n 13 (n 0 z (n 12 z z)) (n 0 z (n 30 z z))))) (n 0 (n 0 (n 11 (n 3 (n 0 (n 35 z z) z) z) (n 0 z (n 17 z z))) (n 9 (n 3 z (n 10 z z)) (n 0 z (n 27 z z)))) (n 21 (n 16 (n 3 z (n 6 z z)) (n 0 z (n 24 z z))) (n 20 (n 0 z (n 15 z z)) (n 0 z (n 32 z z))))))), .le⟩
def r4327 : Row := ⟨(n 0 (n 0 (n (-1) (n 0 (n 1 (n 8 (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) z) (n 0 z (n (-1) z z))) (n 0 z (n 0 (n (-1) (n 1 z z) z) z))) (n 0 (n 0 (n 0 (n (-1) z z) (n (-1) (n (-1) z z) z)) z) (n 0 (n 0 (n (-1) (n 1 z z) z) z) z))) (n 0 (n 0 (n 1 (n 0 (n 1 z z) z) (n 0 (n (-1) (n 1 z z) z) (n (-1) z z))) (n 0 (n 0 z (n (-1) z z)) (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) (n 0 (n (-1) z z) z)) z) (n 0 z (n 0 (n (-1) (n 1 z z) z) z))))) (n 2 (n 0 (n 0 (n 0 (n 0 z (n (-1) (n 1 z z) z)) z) (n 0 (n 0 (n (-1) (n 1 z z) z) z) z)) (n 1 (n 0 (n 0 (n (-1) z z) z) (n 0 (n (-1) (n 1 z z) z) (n (-1) z z))) (n 0 (n 0 z (n (-1) z z)) (n 0 z (n 1 z z))))) (n 0 (n 0 (n 1 (n 0 (n 3 (n 1 z z) z) z) (n 0 z (n (-1) z z))) (n 0 z (n 0 (n (-1) (n 1 z z) z) z))) (n 0 (n 0 (n 0 z (n (-1) z z)) z) (n 0 (n 0 (n (-1) (n 1 z z) z) z) z))))) (n 0 (n 12 (n 0 (n 0 (n 0 z (n 0 (n (-1) (n 1 z z) z) z)) (n 0 (n 0 z (n (-1) z z)) (n 0 z (n 1 z z)))) (n 1 (n 2 (n 0 (n (-1) (n 1 z z) z) (n 0 (n (-1) z z) z)) z) (n 0 z (n 0 (n (-1) (n 1 z z) z) z)))) (n 0 (n 0 (n 2 (n 0 (n 1 z z) (n (-1) (n 1 z z) z)) (n 0 z (n (-1) z z))) (n 0 (n 0 (n (-1) (n 1 z z) z) z) z)) (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) (n 0 (n (-1) (n 1 z z) z) (n 1 z z))) (n 0 (n 0 z (n (-1) z z)) (n 0 z (n 1 z z)))))) (n 5 (n 0 (n 0 (n 0 (n 0 (n 2 (n 1 z z) z) z) z) (n 0 z (n 0 (n (-1) (n 1 z z) z) z))) (n 0 (n 0 (n 0 z (n (-1) z z)) (n 0 z (n (-1) z z))) (n 0 (n 0 (n (-1) (n 1 z z) z) z) z))) (n 0 (n 0 (n 3 (n 0 (n 14 z z) z) (n 0 (n (-1) (n 1 z z) z) (n (-1) z z))) (n 0 (n 0 z (n (-1) z z)) (n 0 z (n 1 z z)))) (n 1 (n 0 (n 0 (n (-1) (n 1 z z) z) z) z) (n 0 z (n 0 (n (-1) (n 1 z z) z) z))))))) (n 0 (n 0 (n 14 (n 0 (n 0 (n 0 (n 0 z (n (-1) (n 1 z z) z)) z) (n 0 (n 0 (n (-1) (n 1 z z) z) z) (n 0 z (n (-1) z z)))) (n 0 (n 1 (n 0 (n 7 z z) z) (n 0 (n (-1) (n 1 z z) z) (n (-1) z z))) (n 0 (n 0 z (n (-1) z z)) (n 0 z (n 1 z z))))) (n 0 (n 0 (n 6 (n 0 (n 0 (n 1 z z) z) z) z) (n 0 z (n 0 (n (-1) (n 1 z z) z) z))) (n 0 (n 0 (n 0 (n (-1) z z) (n (-1) (n (-1) z z) z)) (n 0 z (n 5 z z))) (n 0 (n 0 (n (-1) (n 1 z z) z) z) z)))) (n 13 (n 3 (n 0 (n 8 (n 0 (n 1 z z) z) (n 0 (n (-1) (n 1 z z) z) z)) (n 0 (n 0 z (n (-1) z z)) (n 0 z (n 1 z z)))) (n 1 (n 0 (n 0 (n (-1) (n 1 z z) z) (n 0 (n (-1) z z) z)) (n 0 z (n 7 z z))) (n 0 z (n 0 (n (-1) (n 1 z z) z) z)))) (n 0 (n 0 (n 2 (n 0 z (n (-1) (n 1 z z) z)) z) (n 0 (n 0 (n (-1) (n 1 z z) z) z) z)) (n 1 (n 0 z (n 0 (n (-1) (n 1 z z) z) (n (-1) z z))) (n 0 (n 0 z (n (-1) z z)) (n 0 z (n 1 z z))))))) (n 0 (n 6 (n 3 (n 0 (n 0 (n 0 (n 1 (n 1 z z) z) z) (n 0 z (n (-1) z z))) (n 0 z (n 0 (n (-1) (n 1 z z) z) (n (-1) z z)))) (n 0 (n 0 (n 0 (n 2 z z) (n (-1) (n (-1) z z) z)) z) (n 0 (n 0 (n (-1) (n 1 z z) z) z) z))) (n 0 (n 0 (n 5 (n 0 (n (-1) z z) z) (n 0 (n (-1) (n 1 z z) z) (n (-1) z z))) (n 0 (n 0 z (n (-1) z z)) (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n (-1) (n 1 z z) z) (n 0 (n (-1) z z) z)) (n 0 z (n 4 z z))) (n 0 z (n 0 (n (-1) (n 1 z z) z) z))))) (n 1 (n 0 (n 0 (n 9 (n 0 z (n (-1) (n 1 z z) z)) (n 0 z (n (-1) z z))) (n 0 (n 0 (n (-1) (n 1 z z) z) z) z)) (n 0 (n 0 (n 0 (n (-1) z z) (n 0 (n 1 z z) z)) (n 0 (n (-1) (n 1 z z) z) (n 8 z z))) (n 0 (n 0 z (n (-1) z z)) (n 0 z (n 1 z z))))) (n 0 (n 0 (n 0 (n 0 (n 6 (n 1 z z) z) (n 0 (n (-1) z z) z)) (n 0 z (n (-1) z z))) (n 0 z (n 0 (n (-1) (n 1 z z) z) z))) (n 0 (n 0 (n 0 z (n (-1) z z)) (n 0 z (n (-1) z z))) (n 0 (n 0 (n (-1) (n 1 z z) z) z) z))))))) (n 0 (n 0 (n 0 (n 0 (n 2 (n 0 (n 1 z (n 1 (n 1 (n (-1) z z) z) z)) (n 1 (n 0 z (n 1 z z)) (n 0 z (n (-1) z z)))) (n 1 (n 3 (n 1 (n 9 (n (-1) z z) z) (n 0 (n 1 z z) z)) (n 0 z (n (-1) z z))) (n 0 z (n 1 (n 1 (n (-1) z z) z) z)))) (n 1 (n 0 (n 0 (n 0 z (n 1 (n (-1) z z) z)) (n 0 z (n 1 z z))) (n 0 (n 1 (n 1 (n (-1) z z) z) z) z)) (n 0 (n 0 (n 0 (n (-1) z z) (n 0 (n (-1) z z) z)) (n 1 (n 1 (n (-1) z z) z) (n (-1) z z))) (n 1 (n 0 z (n 1 z z)) (n 0 z (n (-1) z z)))))) (n 0 (n 0 (n 1 (n 10 (n 1 (n 0 (n (-1) z z) z) z) (n 0 z (n 1 z z))) (n 0 z (n 1 (n 1 (n (-1) z z) z) z))) (n 0 (n 1 (n 0 (n 1 z z) (n 1 (n (-1) z z) z)) (n 0 z (n 9 z z))) (n 0 (n 1 (n 1 (n (-1) z z) z) z) z))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) (n 1 (n 1 (n (-1) z z) z) (n 1 z z))) (n 1 (n 0 z (n 1 z z)) (n 0 z (n (-1) z z)))) (n 0 (n 0 (n 1 (n 1 (n (-1) z z) z) z) (n 0 z (n (-1) z z))) (n 0 z (n 1 (n 1 (n (-1) z z) z) z)))))) (n 0 (n 11 (n 0 (n 0 (n 1 (n 0 (n 2 z z) (n 1 (n (-1) z z) z)) z) (n 0 (n 1 (n 1 (n (-1) z z) z) z) z)) (n 0 (n 0 (n 0 (n 4 z z) z) (n 1 (n 1 (n (-1) z z) z) (n 1 z z))) (n 1 (n 0 z (n 1 z z)) (n 0 z (n (-1) z z))))) (n 0 (n 1 (n 0 (n 1 (n 0 (n (-1) z z) z) z) z) (n 0 z (n 1 (n 1 (n (-1) z z) z) z))) (n 1 (n 1 (n 0 (n (-1) z z) (n 1 z z)) (n 0 z (n (-1) z z))) (n 0 (n 1 (n 1 (n (-1) z z) z) z) z)))) (n 3 (n 0 (n 0 (n 11 (n 0 (n 1 z z) z) (n 1 (n 1 (n (-1) z z) z) (n (-1) z z))) (n 1 (n 0 z (n 1 z z)) (n 0 z (n (-1) z z)))) (n 0 (n 0 (n 1 (n (-1) (n (-1) z z) z) (n 0 (n (-1) z z) z)) (n 0 z (n 10 z z))) (n 0 z (n 1 (n 1 (n (-1) z z) z) z)))) (n 1 (n 0 (n 1 (n 0 (n 8 z z) (n 1 (n (-1) z z) z)) z) (n 0 (n 1 (n 1 (n (-1) z z) z) z) z)) (n 0 (n 0 z (n 1 (n 1 (n (-1) z z) z) (n (-1) z z))) (n 1 (n 0 z (n 1 z z)) (n 1 z (n (-1) z z)))))))) (n 0 (n 0 (n 13 (n 1 (n 1 (n 0 (n 1 (n 1 (n (-1) z z) z) z) (n 0 z (n 1 z z))) (n 0 z (n 1 (n 1 (n (-1) z z) z) (n 2 z z)))) (n 0 (n 0 (n 0 (n 1 z z) (n 1 (n (-1) z z) z)) (n 0 z (n (-1) z z))) (n 0 (n 1 (n 1 (n (-1) z z) z) z) z))) (n 0 (n 0 (n 4 z (n 1 (n 1 (n (-1) z z) z) (n (-1) z z))) (n 1 (n 0 z (n 1 z z)) (n 0 z (n (-1) z z)))) (n 0 (n 0 (n 1 (n 2 (n (-1) z z) z) z) (n 0 z (n 3 z z))) (n 0 z (n 1 (n 1 (n (-1) z z) z) z))))) (n 7 (n 1 (n 0 (n 2 (n 0 z (n 1 (n (-1) z z) z)) z) (n 0 (n 1 (n 1 (n (-1) z z) z) z) z)) (n 0 (n 0 (n 0 (n 2 z z) (n 0 (n (-1) z z) z)) (n 1 (n 1 (n (-1) z z) z) (n 1 z z))) (n 1 (n 0 z (n 1 z z)) (n 0 z (n (-1) z z))))) (n 0 (n 1 (n 0 (n 1 (n (-1) (n (-1) z z) z) z) (n 0 z (n (-1) z z))) (n 0 z (n 1 (n 1 (n (-1) z z) z) z))) (n 0 (n 1 (n 0 z (n 1 z z)) (n 0 z (n 2 z z))) (n 0 (n 1 (n 1 (n (-1) z z) z) z) z))))) (n 3 (n 4 (n 1 (n 0 (n 0 z (n 1 (n 1 (n (-1) z z) z) z)) (n 1 (n 0 z (n 1 z z)) (n 0 z (n (-1) z z)))) (n 0 (n 0 (n 1 (n 0 (n (-1) z z) z) (n 0 (n 1 z z) z)) (n 0 z (n (-1) z z))) (n 0 z (n 1 (n 1 (n (-1) z z) z) z)))) (n 1 (n 0 (n 3 (n 0 (n 5 z z) (n 1 (n (-1) z z) z)) z) (n 0 (n 1 (n 1 (n (-1) z z) z) z) z)) (n 0 (n 0 z (n 1 (n 1 (n (-1) z z) z) (n 2 z z))) (n 1 (n 0 z (n 1 z z)) (n 0 z (n (-1) z z)))))) (n 0 (n 0 (n 1 (n 3 (n 1 (n 0 (n (-1) z z) z) z) z) (n 0 z (n 1 (n 1 (n (-1) z z) z) z))) (n 1 (n 1 (n 0 (n 2 z z) (n 1 z z)) (n 0 z (n 2 z z))) (n 0 (n 1 (n 1 (n (-1) z z) z) z) z))) (n 0 (n 0 (n 2 z (n 1 (n 1 (n (-1) z z) z) (n 1 z z))) (n 1 (n 0 z (n 1 z z)) (n 0 z (n (-1) z z)))) (n 0 (n 0 (n 1 (n 1 (n (-1) z z) z) z) (n 0 z (n 2 z z))) (n 0 z (n 2 (n 1 (n (-1) z z) z) z))))))))), .le⟩
def r4328 : Row := ⟨(n 0 (n 0 (n (-1) (n 0 (n 1 (n 8 z z) z) (n 2 (n 0 z (n 1 z z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z)))) (n 0 (n 12 (n 0 z (n 1 z z)) z) (n 5 z (n 0 z (n 1 z z))))) (n 0 (n 0 (n 14 z z) (n 13 (n 3 z (n 1 z z)) (n 0 z (n 1 z z)))) (n 0 (n 6 (n 3 z z) z) (n 1 z z)))) (n 0 (n 0 (n 0 (n 0 (n 2 (n 0 (n 1 z z) z) (n 1 z z)) (n 1 z z)) (n 0 (n 0 (n 1 z z) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)))) (n 0 (n 11 (n 0 (n 0 (n 1 z z) z) z) (n 0 (n 1 z z) (n 1 z z))) (n 3 z (n 1 z z)))) (n 0 (n (-1) (n 13 (n 1 (n 1 z z) z) z) (n 7 (n 1 z z) (n 0 (n 1 z z) z))) (n 3 (n 4 (n 1 z z) (n 1 z z)) (n 0 (n 0 (n 1 z z) (n 1 z z)) z))))), .le⟩
def r4329 : Row := ⟨(n (-262144) (n 0 (n 0 (n 0 (n 4 (n 4 (n 1 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 4 z z)))) (n 0 (n 4 (n 0 (n 4 z z) z) (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 z (n 1 z z))))) (n 0 (n 0 (n 4 (n 0 (n 0 (n 1 z z) z) z) z) (n 0 z (n 0 (n 0 (n 1 z z) z) z))) (n 0 (n 0 (n 0 (n 4 z z) z) (n 0 z (n 4 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)))) (n 4 (n 4 (n 0 (n 4 z (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 4 (n 1 z z) z) z) (n 0 z (n 4 z z))) (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) (n 0 (n 1 (n 4 (n 0 (n 4 z z) (n 0 (n 1 z z) z)) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) (n 4 z z))) (n 0 z (n 0 z (n 1 z z))))))) (n 0 (n 4 (n 4 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) z) (n 0 z (n 0 (n 0 (n 1 z z) z) (n 4 z z)))) (n 0 (n 4 (n 0 (n 4 z z) z) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) (n 1 (n 0 (n 4 z (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 4 (n 1 z z) z) z) (n 0 z (n 4 z z))) (n 0 z (n 0 (n 0 (n 1 z z) z) z))))) (n 4 (n 4 (n 1 (n 4 (n 0 z (n 0 (n 1 z z) z)) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 (n 0 (n 0 (n 4 z z) z) (n 0 (n 0 (n 1 z z) z) (n 4 z z))) (n 0 z (n 0 z (n 1 z z))))) (n 0 (n 0 (n 4 (n 0 (n 4 (n 1 z z) z) z) z) (n 0 z (n 0 (n 0 (n 1 z z) z) z))) (n 0 (n 0 z (n 0 z (n 4 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)))))) (n 0 (n 0 (n 4 (n 4 (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 z (n 4 z z)))) (n 0 (n 4 (n 0 (n 4 (n 1 z z) z) z) z) (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) (n 0 (n 1 (n 4 (n 0 z (n 0 (n 1 z z) z)) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 (n 0 (n 0 (n 4 z z) z) (n 0 (n 0 (n 1 z z) z) (n 4 z z))) (n 0 z (n 0 z (n 1 z z)))))) (n 4 (n 4 (n 0 (n 4 (n 0 (n 0 (n 1 z z) z) z) z) (n 0 z (n 0 (n 0 (n 1 z z) z) z))) (n 0 (n 0 (n 0 (n 4 z z) z) (n 0 z (n 4 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) z))) (n 1 (n 0 (n 4 (n 0 (n 4 z z) z) (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 4 z z))) (n 0 z (n 0 (n 0 (n 1 z z) z) z)))))) (n 0 (n 4 (n 4 (n 1 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) (n 0 z (n 4 z z)))) (n 0 (n 0 (n 0 (n 4 z z) z) (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 z (n 1 z z))))) (n 0 (n 0 (n 4 (n 0 (n 4 (n 1 z z) z) z) z) (n 0 z (n 0 (n 0 (n 1 z z) z) z))) (n 0 (n 0 z (n 0 z (n 4 z z))) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)))) (n 4 (n 1 (n 0 (n 4 z (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 0 z (n 1 z z)))) (n 0 (n 0 (n 0 (n 4 (n 1 z z) z) z) (n 0 z (n 4 z z))) (n 0 z (n 0 (n 0 (n 1 z z) z) z)))) (n 0 (n 1 (n 4 (n 0 (n 4 z z) z) z) (n 0 (n 0 (n 0 (n 1 z z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 1 z z) z) (n 4 z z))) (n 0 z (n 0 z (n 1 z z))))))))) (n 0 (n (-1) (n 0 (n 4 (n 4 (n 0 (n 0 (n 1 z z) (n 0 z (n 1 z z))) (n 0 z (n 1 (n 1 z z) (n 4 z z)))) (n 0 (n 4 (n 0 (n 4 z z) (n 1 z z)) z) (n 0 (n 1 (n 1 z z) z) z))) (n 0 (n 0 (n 4 z (n 1 (n 1 z z) z)) (n 1 (n 0 z (n 1 z z)) z)) (n 0 (n 0 (n 1 (n 4 z z) z) (n 0 z (n 4 z z))) (n 0 z (n 1 (n 1 z z) z))))) (n 4 (n 4 (n 0 (n 4 (n 0 z (n 1 z z)) z) (n 0 (n 1 (n 1 z z) z) z)) (n 0 (n 0 (n 0 (n 4 z z) z) (n 1 (n 1 z z) (n 4 z z))) (n 1 (n 0 z (n 1 z z)) z))) (n 0 (n 0 (n 4 (n 1 (n 4 z z) z) z) (n 0 z (n 1 (n 1 z z) z))) (n 0 (n 1 (n 0 z (n 1 z z)) (n 0 z (n 4 z z))) (n 0 (n 1 (n 1 z z) z) z))))) (n 0 (n 4 (n 4 (n 0 (n 0 z (n 1 (n 1 z z) z)) (n 1 (n 0 z (n 1 z z)) (n 0 z (n 4 z z)))) (n 0 (n 4 (n 1 (n 4 z z) z) z) (n 0 z (n 1 (n 1 z z) z)))) (n 0 (n 0 (n 4 (n 0 z (n 1 z z)) z) (n 0 (n 1 (n 1 z z) z) z)) (n 0 (n 0 (n 0 (n 4 z z) z) (n 1 (n 1 z z) (n 4 z z))) (n 1 (n 0 z (n 1 z z)) z)))) (n 4 (n 4 (n 0 (n 4 (n 1 z z) z) (n 0 z (n 1 (n 1 z z) z))) (n 0 (n 1 (n 0 (n 4 z z) (n 1 z z)) (n 0 z (n 4 z z))) (n 0 (n 1 (n 1 z z) z) z))) (n 0 (n 0 (n 4 (n 0 (n 4 z z) z) (n 1 (n 1 z z) z)) (n 1 (n 0 z (n 1 z z)) z)) (n 0 (n 0 (n 1 (n 1 z z) z) (n 0 z (n 4 z z))) (n 0 z (n 0 (n 1 z z) z))))))) (n 0 (n 0 (n 4 (n 4 (n 0 (n 0 (n 0 z (n 1 z z)) z) (n 0 (n 1 (n 1 z z) z) (n 0 z (n 4 z z)))) (n 0 (n 4 (n 0 (n 4 z z) z) (n 1 (n 1 z z) z)) (n 1 (n 0 z (n 1 z z)) z))) (n 0 (n 0 (n 4 (n 1 z z) z) (n 0 z (n 1 (n 1 z z) z))) (n 0 (n 1 (n 0 (n 4 z z) (n 1 z z)) (n 0 z (n 4 z z))) (n 0 (n 1 (n 1 z z) z) z)))) (n 4 (n 4 (n 0 (n 4 z (n 1 (n 1 z z) z)) (n 1 (n 0 z (n 1 z z)) z)) (n 0 (n 0 (n 1 (n 4 z z) z) (n 0 z (n 4 z z))) (n 0 z (n 1 (n 1 z z) z)))) (n 0 (n 0 (n 4 (n 0 (n 4 z z) (n 1 z z)) z) (n 0 (n 1 (n 1 z z) z) z)) (n 0 (n 0 z (n 1 (n 1 z z) (n 4 z z))) (n 1 (n 0 z (n 1 z z)) z))))) (n 4 (n 4 (n 4 (n 0 (n 0 (n 1 z z) (n 0 z (n 1 z z))) (n 0 z (n 1 (n 1 z z) z))) (n 0 (n 1 (n 0 (n 4 z z) (n 1 z z)) z) (n 0 (n 1 (n 1 z z) z) z))) (n 0 (n 0 (n 4 (n 0 (n 4 z z) z) (n 1 (n 1 z z) z)) (n 1 (n 0 z (n 1 z z)) z)) (n 0 (n 0 (n 1 (n 1 z z) z) (n 0 z (n 4 z z))) (n 0 z (n 1 (n 1 z z) z))))) (n 4 (n 0 (n 0 (n 4 (n 0 z (n 1 z z)) z) (n 0 (n 1 (n 1 z z) z) z)) (n 0 (n 0 (n 0 (n 4 z z) z) (n 1 (n 1 z z) (n 4 z z))) (n 1 (n 0 z (n 1 z z)) z))) (n 0 (n 0 (n 4 (n 1 (n 4 z z) z) z) (n 0 z (n 1 (n 1 z z) z))) (n 0 (n 1 (n 0 z (n 1 z z)) (n 0 z (n 4 z z))) (n 0 (n 1 (n 1 z z) z) z)))))))), .eq⟩
def r4330 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 24 (n 12 (n 0 (n 0 (n (-1) (n 0 (n 1 z z) z) z) (n 1 (n 1 z z) (n (-2) z z))) (n 1 (n 0 z (n 1 z z)) (n (-1) (n (-2) (n 1 z z) z) (n 2 z z)))) (n 1 (n 2 (n 1 (n 18 z z) (n (-2) z z)) z) (n 0 (n (-1) (n (-2) (n 1 z z) z) z) (n 1 (n 1 z z) z)))) (n 1 (n 0 (n 14 (n 0 z (n 1 z z)) (n (-1) (n (-2) (n 1 z z) z) z)) (n (-1) (n 1 (n 1 z z) (n (-2) z z)) (n 0 z (n 1 z z)))) (n 0 (n 0 (n (-1) (n 2 (n 1 z z) z) z) (n 1 (n 1 z z) (n 14 z z))) (n 1 (n 0 z (n 1 z z)) (n (-1) (n (-2) (n 1 z z) z) z))))) (n 20 (n 12 (n 1 (n 22 (n 1 z (n (-2) (n 1 z z) z)) (n 0 z (n 1 z z))) (n 0 (n (-1) (n (-2) (n 1 z z) z) z) (n 1 (n 1 z z) z))) (n 0 (n 1 (n 0 (n 14 z z) (n 1 z z)) (n (-1) (n (-2) (n 1 z z) z) (n 22 z z))) (n (-1) (n 1 (n 1 z z) (n (-2) z z)) (n 0 z (n 1 z z))))) (n 0 (n 0 (n 6 (n (-1) (n 22 (n 1 z z) z) z) (n 1 (n 1 z z) z)) (n 1 (n 0 z (n 1 z z)) (n (-1) (n (-2) (n 1 z z) z) z))) (n 0 (n (-1) (n 1 (n 1 z z) (n (-2) z z)) (n 0 z (n 6 z z))) (n 0 (n (-1) (n (-2) (n 1 z z) z) z) (n 1 (n 1 z z) z)))))) (n 0 (n 24 (n 16 (n 0 (n 0 (n 0 z (n 1 z z)) (n (-1) (n (-2) (n 1 z z) z) z)) (n (-1) (n 1 (n 1 z z) (n (-2) z z)) (n 0 z (n 2 z z)))) (n 0 (n 2 (n (-1) (n 10 (n 1 z z) z) z) (n 1 (n 1 z z) z)) (n 1 (n 0 z (n 1 z z)) (n (-1) (n (-2) (n 1 z z) z) z)))) (n 0 (n 1 (n 10 (n 1 z (n (-2) (n 1 z z) z)) z) (n 0 (n (-1) (n (-2) (n 1 z z) z) z) (n 1 (n 1 z z) z))) (n 0 (n 1 (n 0 (n 2 z z) (n 1 z z)) (n (-1) (n (-2) (n 1 z z) z) (n 10 z z))) (n (-1) (n 1 (n 1 z z) (n (-2) z z)) (n 0 z (n 1 z z)))))) (n 16 (n 8 (n 0 (n 18 (n (-1) (n 0 (n 1 z z) z) z) (n 1 (n 1 z z) z)) (n 1 (n 0 z (n 1 z z)) (n (-1) (n (-2) (n 1 z z) z) z))) (n 0 (n (-1) (n 1 (n 2 z z) (n (-2) z z)) (n 0 z (n 18 z z))) (n 0 (n (-1) (n (-2) (n 1 z z) z) z) (n 1 (n 1 z z) z)))) (n 1 (n 0 (n 2 (n 0 (n 22 z z) (n 1 z z)) (n (-1) (n (-2) (n 1 z z) z) z)) (n (-1) (n 1 (n 1 z z) (n (-2) z z)) (n 0 z (n 1 z z)))) (n 0 (n 0 (n (-1) (n (-2) (n 1 z z) z) z) (n 1 (n 1 z z) (n 2 z z))) (n 1 (n 0 z (n 1 z z)) (n 0 (n (-2) (n 1 z z) z) z))))))) (n 0 (n 0 (n 24 (n 8 (n 1 (n 0 (n 1 z (n (-2) (n 1 z z) z)) (n 0 z (n 1 z z))) (n 0 (n (-1) (n (-2) (n 1 z z) z) z) (n 1 (n 1 z z) (n (-2) z z)))) (n 0 (n 2 (n 0 (n 14 z z) (n 1 z z)) (n (-1) (n (-2) (n 1 z z) z) z)) (n (-1) (n 1 (n 1 z z) (n (-2) z z)) (n 0 z (n 1 z z))))) (n 0 (n 0 (n 10 (n (-1) (n 0 (n 1 z z) z) z) (n 1 (n 1 z z) z)) (n 1 (n 0 z (n 1 z z)) (n (-1) (n (-2) (n 1 z z) z) z))) (n 0 (n (-1) (n 1 (n (-2) z z) (n (-2) z z)) (n 0 z (n 10 z z))) (n 0 (n (-1) (n (-2) (n 1 z z) z) z) (n 1 (n 1 z z) z))))) (n 20 (n 4 (n 0 (n 22 (n 0 z (n 1 z z)) (n (-1) (n (-2) (n 1 z z) z) z)) (n (-1) (n 1 (n 1 z z) (n (-2) z z)) (n 0 z (n 1 z z)))) (n 0 (n 0 (n (-1) (n 2 (n 1 z z) z) z) (n 1 (n 1 z z) (n 22 z z))) (n 1 (n 0 z (n 1 z z)) (n (-1) (n (-2) (n 1 z z) z) z)))) (n 0 (n 1 (n 2 (n 1 (n 22 z z) (n (-2) (n 1 z z) z)) z) (n 0 (n (-1) (n (-2) (n 1 z z) z) z) (n 1 (n 1 z z) z))) (n 0 (n 1 (n 0 z (n 1 z z)) (n (-1) (n (-2) (n 1 z z) z) (n (-2) z z))) (n (-1) (n 1 (n 1 z z) (n (-2) z z)) (n 0 z (n 1 z z))))))) (n 0 (n 20 (n 4 (n 0 (n 0 (n (-1) (n 0 (n 1 z z) z) z) (n 1 (n 1 z z) (n (-2) z z))) (n 1 (n 0 z (n 1 z z)) (n (-1) (n (-2) (n 1 z z) z) (n 2 z z)))) (n 0 (n (-1) (n 1 (n 6 z z) (n (-2) z z)) z) (n 0 (n (-1) (n (-2) (n 1 z z) z) z) (n 1 (n 1 z z) z)))) (n 1 (n 0 (n 6 (n 0 (n 22 z z) (n 1 z z)) (n (-1) (n (-2) (n 1 z z) z) z)) (n (-1) (n 1 (n 1 z z) (n (-2) z z)) (n 0 z (n 1 z z)))) (n 0 (n 0 (n (-1) (n (-2) (n 1 z z) z) z) (n 1 (n 1 z z) (n 6 z z))) (n 1 (n 0 z (n 1 z z)) (n (-1) (n (-2) (n 1 z z) z) z))))) (n 16 (n 0 (n 1 (n 18 (n 1 z (n (-2) (n 1 z z) z)) z) (n 0 (n (-1) (n (-2) (n 1 z z) z) z) (n 1 (n 1 z z) z))) (n 0 (n 1 (n 0 (n (-2) z z) (n 1 z z)) (n (-1) (n (-2) (n 1 z z) z) (n 18 z z))) (n (-1) (n 1 (n 1 z z) (n (-2) z z)) (n 0 z (n 1 z z))))) (n 0 (n 0 (n 10 (n (-1) (n 18 (n 1 z z) z) z) (n 1 (n 1 z z) z)) (n 1 (n 0 z (n 1 z z)) (n (-1) (n (-2) (n 1 z z) z) z))) (n 0 (n (-1) (n 1 (n 1 z z) (n (-2) z z)) (n 0 z (n (-2) z z))) (n 0 (n (-1) (n (-2) (n 1 z z) z) z) (n 0 (n 1 z z) z)))))))) (n 0 (n 0 (n 0 (n 24 (n 8 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) (n 1 (n 1 (n (-2) z z) z) z)) (n 1 (n 0 (n 0 (n 1 z z) z) (n 1 z z)) (n 0 z (n 6 z z)))) (n 1 (n 2 (n 1 (n 14 (n (-2) z z) z) z) (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 1 (n 1 (n (-2) z z) z) (n 1 z z))))) (n 1 (n 0 (n 18 (n 0 (n 0 (n 1 z z) z) (n 1 (n (-2) z z) z)) z) (n 0 (n 1 (n 1 (n (-2) z z) z) z) (n 0 (n 0 (n 1 z z) z) z))) (n 0 (n 0 (n 0 (n 6 z z) z) (n 1 (n 1 (n (-2) z z) z) (n 18 z z))) (n 1 (n 0 (n 0 (n 1 z z) z) (n 1 z z)) (n 0 z (n (-2) z z)))))) (n 20 (n 0 (n 1 (n 22 (n 1 (n 0 (n (-2) z z) z) z) (n 0 (n 0 (n 1 z z) z) (n 1 z z))) (n 0 z (n 1 (n 1 (n (-2) z z) z) (n 1 z z)))) (n 0 (n 1 (n 0 (n 2 (n 1 z z) z) (n 1 z z)) (n 0 z (n 22 z z))) (n 0 (n 1 (n 1 (n (-2) z z) z) z) (n 0 (n 0 (n 1 z z) z) z)))) (n 0 (n 0 (n 14 (n 0 (n 22 z z) (n 0 (n 1 z z) z)) (n 1 (n 1 (n (-2) z z) z) z)) (n 1 (n 0 (n 0 (n 1 z z) z) (n 1 z z)) (n 0 z (n (-2) z z)))) (n 0 (n 0 (n 1 (n 1 (n (-2) z z) z) z) (n 0 (n 0 (n 1 z z) z) (n 14 z z))) (n 0 z (n 1 (n 1 (n (-2) z z) z) (n 1 z z))))))) (n 0 (n 24 (n 0 (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) (n 1 (n (-2) z z) z)) z) (n 0 (n 1 (n 1 (n (-2) z z) z) z) (n 0 (n 0 (n 1 z z) z) (n 2 z z)))) (n 0 (n 2 (n 0 (n 6 z z) z) (n 1 (n 1 (n (-2) z z) z) z)) (n 1 (n 0 (n 0 (n 1 z z) z) (n 1 z z)) (n 0 z (n (-2) z z))))) (n 0 (n 1 (n 10 (n 1 (n 0 (n (-2) z z) z) z) (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 1 (n 1 (n (-2) z z) z) (n 1 z z)))) (n 0 (n 1 (n 0 (n 2 (n 1 z z) z) (n 1 z z)) (n 0 z (n 10 z z))) (n 0 (n 1 (n 1 (n (-2) z z) z) z) (n 0 (n 0 (n 1 z z) z) z))))) (n 16 (n 0 (n 0 (n 18 (n 0 z (n 0 (n 1 z z) z)) (n 1 (n 1 (n (-2) z z) z) z)) (n 1 (n 0 (n 0 (n 1 z z) z) (n 1 z z)) (n 0 z (n (-2) z z)))) (n 0 (n 0 (n 1 (n 10 (n (-2) z z) z) z) (n 0 (n 0 (n 1 z z) z) (n 18 z z))) (n 0 z (n 1 (n 1 (n (-2) z z) z) (n 1 z z))))) (n 1 (n 0 (n 2 (n 0 (n 18 (n 1 z z) z) (n 1 z z)) z) (n 0 (n 1 (n 1 (n (-2) z z) z) z) (n 0 (n 0 (n 1 z z) z) z))) (n 0 (n 0 z (n 1 (n 1 (n (-2) z z) z) (n 10 z z))) (n 1 (n 0 (n 0 (n 1 z z) z) (n 1 z z)) (n 0 z (n (-2) z z)))))))) (n (-2) (n 0 (n 24 (n 4 (n 1 (n 0 (n 1 (n 0 (n (-2) z z) z) z) (n 0 (n 0 (n 1 z z) z) (n 1 z z))) (n 0 z (n 1 (n 1 (n (-2) z z) z) (n 2 z z)))) (n 0 (n 6 (n 0 (n 10 (n 1 z z) z) (n 1 z z)) z) (n 0 (n 1 (n 1 (n (-2) z z) z) z) (n 0 (n 0 (n 1 z z) z) z)))) (n 0 (n 0 (n 10 (n 0 z (n 0 (n 1 z z) z)) (n 1 (n 1 (n (-2) z z) z) z)) (n 1 (n 0 (n 0 (n 1 z z) z) (n 1 z z)) (n 0 z (n (-2) z z)))) (n 0 (n 0 (n 1 (n 2 (n (-2) z z) z) z) (n 0 (n 0 (n 1 z z) z) (n 10 z z))) (n 0 z (n 1 (n 1 (n (-2) z z) z) (n 1 z z)))))) (n 16 (n 4 (n 0 (n 18 (n 0 (n 0 (n 1 z z) z) (n 1 (n (-2) z z) z)) z) (n 0 (n 1 (n 1 (n (-2) z z) z) z) (n 0 (n 0 (n 1 z z) z) z))) (n 0 (n 0 (n 0 (n 2 z z) z) (n 1 (n 1 (n (-2) z z) z) (n 18 z z))) (n 1 (n 0 (n 0 (n 1 z z) z) (n 1 z z)) (n 0 z (n (-2) z z))))) (n 0 (n 1 (n 2 (n 1 (n 22 (n (-2) z z) z) z) (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 1 (n 1 (n (-2) z z) z) (n 1 z z)))) (n 0 (n 1 (n 0 (n 0 (n 1 z z) z) (n 1 z z)) (n 0 z (n 2 z z))) (n 0 (n 1 (n 1 (n (-2) z z) z) z) (n 0 (n 0 (n 1 z z) z) z)))))) (n 24 (n 20 (n 4 (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) (n 1 (n 1 (n (-2) z z) z) z)) (n 1 (n 0 (n 0 (n 1 z z) z) (n 1 z z)) (n 0 z (n (-2) z z)))) (n 0 (n 0 (n 1 (n 6 (n (-2) z z) z) z) (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 1 (n 1 (n (-2) z z) z) (n 1 z z))))) (n 1 (n 0 (n 6 (n 0 (n 22 (n 1 z z) z) (n 1 (n (-2) z z) z)) z) (n 0 (n 1 (n 1 (n (-2) z z) z) z) (n 0 (n 0 (n 1 z z) z) z))) (n 0 (n 0 z (n 1 (n 1 (n (-2) z z) z) (n 6 z z))) (n 1 (n 0 (n 0 (n 1 z z) z) (n 1 z z)) (n 0 z (n (-2) z z)))))) (n 20 (n 0 (n 1 (n 14 (n 1 (n 0 (n (-2) z z) z) z) (n 0 (n 0 (n 1 z z) z) z)) (n 0 z (n 1 (n 1 (n (-2) z z) z) (n 1 z z)))) (n 0 (n 1 (n 0 (n 2 (n 1 z z) z) (n 1 z z)) (n 0 z (n 14 z z))) (n 0 (n 1 (n 1 (n (-2) z z) z) z) (n 0 (n 0 (n 1 z z) z) z)))) (n 0 (n 0 (n 2 (n 0 (n 14 z z) z) (n 1 (n 1 (n (-2) z z) z) z)) (n 1 (n 0 (n 0 (n 1 z z) z) (n 1 z z)) (n 0 z (n (-2) z z)))) (n 0 (n 0 (n 1 (n 1 (n (-2) z z) z) z) (n 0 (n 0 (n 1 z z) z) (n 2 z z))) (n 0 z (n 0 (n 1 (n (-2) z z) z) (n 1 z z)))))))))), .le⟩
def r4331 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 3 (n 0 (n 0 (n 11 (n 0 (n 3 z z) z) (n 0 (n 0 (n (-1) z z) z) z)) (n 0 z (n 0 z (n (-4) z z)))) (n 0 (n (-4) (n 0 (n 2 (n (-1) z z) z) (n 0 (n 3 z z) z)) (n 0 z (n 11 z z))) (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) (n 0 (n 0 (n 1 (n 0 (n 12 z z) (n 0 (n (-1) z z) z)) (n 0 z (n 3 z z))) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) (n 5 (n 0 (n 0 (n (-4) z z) (n 0 (n 11 z z) z)) (n 0 (n 0 (n (-1) z z) z) (n 2 z z))) (n 0 z (n 0 z (n (-1) z z)))))) (n 2 (n (-3) (n 0 (n 3 (n 0 (n 7 (n (-1) z z) z) z) z) (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) (n 2 (n 0 (n 0 z (n 0 (n 7 z z) z)) (n 0 z (n 4 z z))) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) (n 0 (n 0 (n (-1) (n 0 (n 3 z z) z) (n 0 (n 0 (n (-1) z z) z) (n 7 z z))) (n 0 z (n 0 z (n (-1) z z)))) (n 8 (n 0 (n 0 (n 0 (n (-1) z z) z) z) z) (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))))) (n 1 (n 2 (n (-1) (n 0 (n 0 (n 0 (n 5 z z) (n 0 (n (-1) z z) z)) z) (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 z (n (-6) z z)))) (n 1 (n (-6) (n 0 (n 1 z z) (n 0 (n 5 z z) z)) (n 0 (n 0 (n (-1) z z) z) z)) (n 0 z (n 0 z (n (-1) z z))))) (n 0 (n 0 (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 z (n 5 z z))) (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) (n 7 (n 0 (n 0 (n (-6) z z) z) (n 0 z (n 1 z z))) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)))) (n 1 (n (-5) (n 0 (n 2 (n 0 (n 10 z z) z) (n 0 (n 0 (n (-1) z z) z) (n 1 z z))) (n 0 z (n 0 z (n (-1) z z)))) (n 3 (n 0 (n 0 (n (-2) (n (-1) z z) z) (n 0 (n 10 z z) z)) (n 0 z (n 3 z z))) (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) (n 0 (n 0 (n (-3) (n 0 (n 2 z z) (n 0 (n (-1) z z) z)) (n 0 z (n 9 z z))) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) (n 10 (n 0 z (n 0 (n 0 (n (-1) z z) z) (n (-2) z z))) (n 0 z (n 1 z (n (-1) z z)))))))) (n 0 (n 0 (n 2 (n 0 (n 0 (n 12 (n 0 (n 4 (n (-1) z z) z) z) z) (n 0 z (n 0 (n 0 (n (-1) z z) z) (n (-5) z z)))) (n 0 (n (-5) (n 0 (n 1 z z) (n 0 (n 4 z z) z)) (n 0 z (n 12 z z))) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n (-1) z z) z) (n 4 z z))) (n 0 z (n 0 z (n (-1) z z)))) (n 6 (n 0 (n 0 (n (-5) (n (-1) z z) z) z) (n 0 z (n 1 z z))) (n 0 z (n 0 (n 0 (n (-1) z z) z) z))))) (n 1 (n (-5) (n 0 (n 2 (n 0 (n 9 z z) (n 0 (n (-1) z z) z)) z) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) (n 3 (n 0 (n 0 (n (-1) z z) (n 0 (n 8 z z) z)) (n 0 (n 0 (n (-1) z z) z) (n 3 z z))) (n 0 z (n 0 z (n (-1) z z))))) (n 0 (n 0 (n (-2) (n 0 (n 3 (n (-1) z z) z) z) (n 0 z (n 8 z z))) (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) (n 9 (n 0 z (n 0 z (n (-1) z z))) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))))) (n 0 (n 2 (n (-3) (n 0 (n 1 (n 0 (n 6 z z) z) (n 0 (n 0 (n (-1) z z) z) z)) (n 0 z (n 0 z (n (-6) z z)))) (n 1 (n 0 (n 0 (n 0 (n (-1) z z) z) (n 0 (n 6 z z) z)) (n 0 z (n 1 z z))) (n 0 z (n 0 (n 0 (n (-1) z z) z) z)))) (n 0 (n 0 (n (-1) (n 0 (n 4 z z) (n 0 (n (-1) z z) z)) (n 0 z (n 6 z z))) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z)) (n 7 (n 0 z (n 0 (n 0 (n (-1) z z) z) z)) (n 0 z (n 0 z (n (-1) z z)))))) (n 1 (n 0 (n 0 (n 1 (n 0 (n 10 (n (-1) z z) z) z) (n 0 z (n 2 z z))) (n 0 z (n 0 (n 0 (n (-1) z z) z) z))) (n 4 (n 0 (n 0 (n (-3) z z) (n 0 (n 11 z z) z)) (n 0 z (n 2 z z))) (n 0 (n 0 (n 0 (n (-1) z z) z) z) z))) (n 0 (n 0 (n (-3) (n 0 (n 2 z z) (n 0 (n 2 z z) z)) (n 0 (n 0 (n (-1) z z) z) (n 10 z z))) (n 0 z (n 0 z (n (-1) z z)))) (n 10 (n 0 (n 0 (n 0 (n (-1) z z) z) z) (n 0 z (n (-3) z z))) (n 0 z (n 2 (n 0 (n (-1) z z) z) z)))))))) (n 0 (n 0 (n (-1) (n 3 (n 0 (n 0 (n 12 (n 0 (n 3 z z) (n (-1) z z)) z) (n 0 (n (-1) (n (-1) z z) z) (n 0 z (n (-4) z z)))) (n 0 (n (-5) (n 0 (n 1 z z) (n 0 (n 4 z z) z)) (n (-1) (n (-1) z z) (n 11 z z))) (n (-1) (n 0 z (n (-1) z z)) z))) (n 0 (n (-1) (n 1 (n (-1) (n 12 z z) z) (n 0 z (n 4 z z))) (n 0 z (n (-1) (n (-1) z z) z))) (n 5 (n (-1) (n 0 (n (-4) z z) (n (-1) (n 12 z z) z)) (n 0 z (n 2 z z))) (n 0 (n (-1) (n (-1) z z) z) z)))) (n 2 (n (-4) (n 0 (n 2 (n 0 (n 8 z z) z) (n (-1) (n (-1) z z) z)) (n (-1) (n 0 z (n (-1) z z)) z)) (n 2 (n 0 (n (-1) (n (-1) z z) (n 0 (n 7 z z) z)) (n 0 z (n 3 z z))) (n 0 z (n (-1) (n (-1) z z) z)))) (n (-1) (n 0 (n (-1) (n 0 (n 3 z z) (n (-1) z z)) (n 0 z (n 8 z z))) (n 0 (n (-1) (n (-1) z z) z) z)) (n 9 (n 0 z (n (-1) (n (-1) z z) z)) (n (-1) (n 0 z (n (-1) z z)) z))))) (n 0 (n 2 (n (-2) (n (-1) (n 0 (n (-1) (n 6 z z) z) (n 0 z (n (-1) z z))) (n 0 z (n (-1) (n (-1) z z) (n (-6) z z)))) (n 1 (n (-6) (n 0 z (n (-1) (n 6 z z) z)) z) (n 0 (n (-1) (n (-1) z z) z) z))) (n 0 (n 0 (n 0 (n 0 (n 1 z z) z) (n (-1) (n (-1) z z) (n 6 z z))) (n (-1) (n 0 z (n (-1) z z)) z)) (n 7 (n 0 (n (-1) (n (-6) z z) (n 0 (n 1 z z) z)) (n 0 z (n 1 z z))) (n 0 z (n (-1) (n (-1) z z) z))))) (n 1 (n (-6) (n 0 (n 1 (n 0 (n 10 z z) (n (-1) z z)) (n 0 z (n 1 z z))) (n 0 (n (-1) (n (-1) z z) z) z)) (n 4 (n 0 (n 0 (n (-2) z z) (n 0 (n 10 z z) z)) (n (-1) (n (-1) z z) (n 2 z z))) (n (-1) (n 0 z (n (-1) z z)) z))) (n 0 (n (-1) (n (-3) (n (-1) (n 2 z z) (n 0 (n 1 z z) z)) (n 0 z (n 10 z z))) (n 0 z (n (-1) (n (-1) z z) z))) (n 10 (n (-1) (n 0 z (n (-1) z z)) (n 0 z (n (-2) z z))) (n 0 (n (-1) (n (-1) z z) z) (n 2 z z))))))) (n 0 (n 0 (n 2 (n (-1) (n 0 (n 12 (n 0 (n 5 z z) z) (n (-1) (n (-1) z z) z)) (n (-1) (n 0 z (n (-1) z z)) (n 0 z (n (-6) z z)))) (n (-1) (n (-5) (n (-1) (n 1 z z) (n 0 (n 4 z z) z)) z) (n 0 z (n (-1) (n (-1) z z) z)))) (n (-1) (n 0 (n 0 (n 0 z (n (-1) z z)) (n 0 z (n 4 z z))) (n 0 (n (-1) (n (-1) z z) z) z)) (n 6 (n 0 (n 0 (n (-6) z z) z) (n (-1) (n (-1) z z) (n 1 z z))) (n (-1) (n 0 z (n (-1) z z)) z)))) (n 1 (n (-5) (n (-1) (n 2 (n (-1) (n 9 z z) z) (n 0 z (n (-1) z z))) (n 0 z (n (-1) (n (-1) z z) z))) (n 3 (n (-1) (n 0 (n (-2) z z) (n (-1) (n 9 z z) z)) (n 0 z (n 3 z z))) (n 0 (n (-1) (n (-1) z z) z) z))) (n 0 (n 0 (n (-2) (n 0 (n 3 z z) z) (n (-1) (n (-1) z z) (n 8 z z))) (n (-1) (n 0 z (n (-1) z z)) z)) (n 9 (n 0 (n (-1) (n (-1) z z) z) (n 0 z (n (-2) z z))) (n 0 z (n (-1) (n (-1) z z) z)))))) (n 3 (n 2 (n (-3) (n 0 (n 0 (n 0 (n 6 z z) (n (-1) z z)) z) (n 0 (n (-1) (n (-1) z z) z) z)) (n 2 (n 0 (n 0 z (n 0 (n 7 z z) z)) (n (-1) (n (-1) z z) z)) (n (-1) (n 0 z (n (-1) z z)) z))) (n 0 (n (-1) (n (-1) (n (-1) (n 3 z z) z) (n 0 z (n 7 z z))) (n 0 z (n (-1) (n (-1) z z) z))) (n 8 (n (-1) (n 0 z (n (-1) z z)) z) (n 0 (n (-1) (n (-1) z z) z) z)))) (n 1 (n 0 (n 0 (n 1 (n 0 (n 11 z z) z) (n (-1) (n (-1) z z) (n 3 z z))) (n (-1) (n 0 z (n (-1) z z)) z)) (n 5 (n 0 (n (-1) (n (-4) z z) (n 0 (n 11 z z) z)) (n 0 z (n 2 z z))) (n 0 z (n (-1) (n (-1) z z) z)))) (n (-1) (n 0 (n (-4) (n 0 (n 2 z z) (n (-1) (n 3 z z) z)) (n 0 z (n 11 z z))) (n 0 (n (-1) (n (-1) z z) z) z)) (n 11 (n 0 z (n (-1) (n (-1) z z) (n (-4) z z))) (n (-1) (n 0 z (n (-1) z z)) (n 3 z z))))))))), .eq⟩
def r4332 : Row := ⟨(n (-3499) z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z))) z)))), .le⟩
def r4333 : Row := ⟨(n 0 z (n 0 z (n 0 (n (-1) z z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z))) z)))), .le⟩
def r4334 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)))) z) (n 0 (n (-1) z z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z))) z)))), .le⟩
def r4335 : Row := ⟨(n (-20999) z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-3) z z) z)) z) z)))) z) (n 0 (n 3 z z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 3 z z) z)) z) z))) z)))), .le⟩
def r4336 : Row := ⟨(n (-59999) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 6 z z) z)) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 2 z z) z)) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)))) z) z)), .le⟩
def r4337 : Row := ⟨(n (-5396000) (n 20 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-24) z z) z)) z) z)))) z) z) (n 0 z (n 0 (n 27 z z) z))), .le⟩
def r4338 : Row := ⟨(n (-8443654) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 855 z z) z)) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 285 z z) z)) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1079) z z) z)) z) z)))) z) (n 0 (n 1249 z z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1250 z z) z)) z) z))) z)))), .le⟩
def r4339 : Row := ⟨(n (-8218788) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 855 z z) z)) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 284 z z) z)) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1079) z z) z)) z) z)))) z) (n 0 (n 1249 z z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1249 z z) z)) z) z))) z)))), .le⟩
def r4340 : Row := ⟨(n (-8144175) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 855 z z) z)) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 284 z z) z)) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1079) z z) z)) z) z)))) z) (n 0 (n 1249 z z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1249 z z) z)) z) z))) z)))), .le⟩
def r4341 : Row := ⟨(n (-8113225) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 855 z z) z)) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 284 z z) z)) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1079) z z) z)) z) z)))) z) (n 0 (n 1249 z z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1249 z z) z)) z) z))) z)))), .le⟩
def r4342 : Row := ⟨(n (-72692046) (n 235 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 384 z z) z)) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 284 z z) z)) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-970) z z) z)) z) z)))) z) (n 0 (n 1495 z z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1326 z z) z)) z) z))) z)))), .le⟩
def r4343 : Row := ⟨(n (-201721429) (n 706 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-559) z z) z)) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 284 z z) z)) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-759) z z) z)) z) z)))) z) (n 0 (n 1962 z z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1437 z z) z)) z) z))) z)))), .le⟩
def r4344 : Row := ⟨(n (-356502766) (n 1272 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1690) z z) z)) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 284 z z) z)) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-520) z z) z)) z) z)))) z) (n 0 (n 2478 z z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1497 z z) z)) z) z))) z)))), .le⟩
def r4345 : Row := ⟨(n (-549979437) (n 1979 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-3103) z z) z)) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 284 z z) z)) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-245) z z) z)) z) z)))) z) (n 0 (n 3055 z z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1460 z z) z)) z) z))) z)))), .le⟩
def r4346 : Row := ⟨(n 1 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z) z))), .le⟩
def r4347 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) z) z)))), .le⟩
def r4348 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z))))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z) z))), .le⟩
def r4349 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z) z)) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) z) z) z))), .le⟩
def r4350 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z) z)) (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z) z)))), .le⟩
def r4351 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z) z))), .le⟩
def r4352 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z)) z) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z) z))), .le⟩
def r4353 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z) z))), .le⟩
def r4354 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z))) z))), .le⟩
def r4355 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)) z)) z)), .le⟩
def r4356 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z)) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z)) z) z)), .le⟩
def r4357 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z)) z) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)) z)) z)), .le⟩
def r4358 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z) z) z))), .le⟩
def r4359 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z)) z)), .le⟩
def r4360 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z)) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z)) z)), .le⟩
def r4361 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z)) z)), .le⟩
def r4362 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)) z)))), .le⟩
def r4363 : Row := ⟨(n 1482269 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z)) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z)) z) z) z)))), .le⟩
def r4364 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z))) z) z) z), .le⟩
def r4365 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z))) z) z)), .le⟩
def r4366 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z))) z)) z), .le⟩
def r4367 : Row := ⟨(n (-15) z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-524288) z z) z)) z)) z) z)) z))), .le⟩
def r4368 : Row := ⟨(n 10485745 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z)) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 8388608 z z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n (-4194304) z z) z)) z)))) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z)) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z)) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 4194304 z z) z)) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 10485760 z z) z)) z)) z) z))))), .le⟩
def r4369 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)))) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z)))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z)) z)), .le⟩
def r4370 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 3 z z) z)) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)) z) z))) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-3) z z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z)))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-3) z z) z)) z)) z)) z)) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z)) z) z))))), .le⟩
def r4371 : Row := ⟨(n (-15) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 3145728 z z) z)) z))) z) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z)) z) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z))) z) z) z))), .le⟩
def r4372 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)))) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)))))), .le⟩
def r4373 : Row := ⟨(n (-15) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z)) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z)) z))) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z)) z))) z) z)), .le⟩
def r4374 : Row := ⟨(n (-15) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z)) z)) z) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z)) z)))) z)), .le⟩
def r4375 : Row := ⟨(n (-15) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z)) z)) z) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z)) z)))) z)), .le⟩
def r4376 : Row := ⟨(n (-15) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z)) z)))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z))) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z)) z)) z))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z))) z) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z))) z)) z))), .le⟩
def r4377 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) z) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z) z))), .le⟩
def r4378 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) z) z)) z)), .le⟩
def r4379 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) z) z) z)) z), .le⟩
def r4380 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) z) z) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) z)) z) z)), .le⟩
def r4381 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z)) z) z), .le⟩
def r4382 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)))) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)))) z)), .le⟩
def r4383 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) z)))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z)) z)), .le⟩
def r4384 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z)) z)), .le⟩
def r4385 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)))) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) z))))), .le⟩
def r4386 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z))) z), .le⟩
def r4387 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z)))), .le⟩
def r4388 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)))) z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z))) z))), .le⟩
def r4389 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) z) z)) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)))) z)), .le⟩
def r4390 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) z)) z) (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)))))), .le⟩
def r4391 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) z)))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) z))))), .le⟩
def r4392 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)))) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)))) z) z) z)), .le⟩
def r4393 : Row := ⟨(n 5242874 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1048575) z z) z)) z)))) z) z)) z), .le⟩
def r4394 : Row := ⟨(n (-28) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 5 z z) z)) z)))) z) z)) z), .le⟩
def r4395 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) z) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)))) z) z) z)), .le⟩
def r4396 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z)))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) z) z) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z))))), .le⟩
def r4397 : Row := ⟨(n (-15) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z))) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z))) z) z) z)) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z)) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z))) z) z) z))), .le⟩
def r4398 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z))) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)) z)))), .le⟩
def r4399 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z) z)) z)), .le⟩
def r4400 : Row := ⟨(n (-15) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z))) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z)) z)) z)) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z))) z)) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z)) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z))) z) z) z))), .le⟩
def r4401 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)))) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)))) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)))))), .le⟩
def r4402 : Row := ⟨(n 1572849 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-524288) z z) z)) z)))) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z)) z) z)))) z), .le⟩
def r4403 : Row := ⟨(n 2621425 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-524288) z z) z)) z)))) z) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z)) z) z))) z)), .le⟩
def r4404 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-3) z z) z)) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z)) z) z))) (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 3 z z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z)))) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 3 z z) z)) z)) z)) z)) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2) z z) z)) z)) z) z))))), .le⟩
def r4405 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) z) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)))) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z)))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)) z)) z)), .le⟩
def r4406 : Row := ⟨(n 1572849 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 5242880 z z) z)) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z)) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z)))) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-4194304) z z) z)) z)) z)) z) z))), .le⟩
def r4407 : Row := ⟨(n 262129 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z)) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n (-262144) z z) z)) z)))) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-524288) z z) z)) z)) z) z)))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 524288 z z) z)) z)) z) z)) z))), .le⟩
def r4408 : Row := ⟨(n (-15) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z)) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-524288) z z) z)) z)) z) z)))) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-524288) z z) z)) z)) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2621440 z z) z)) z)) z) z)) z))), .le⟩
def r4409 : Row := ⟨(n 1048574 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z)) z) z)) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1048575) z z) z)) z)))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 10485760 z z) z)) z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 6291456 z z) z)) z)) z) z)) z) z)), .le⟩
def r4410 : Row := ⟨(n 524273 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z)) z))) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-524288) z z) z)) z)))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 6291456 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z)) z))) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 4194304 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z)) z))) z) z)), .le⟩
def r4411 : Row := ⟨(n 5242874 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1048575) z z) z)) z)))) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 4194304 z z) z)) z)) z) z) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z)) z) z) z)) z)), .le⟩
def r4412 : Row := ⟨(n (-15) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z)))) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z))) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 3145728 z z) z)) z))) z)))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z)) z) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z))) z) z) z))), .le⟩
def r4413 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z))) z) z) z))), .le⟩
def r4414 : Row := ⟨(n (-15) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z)) z) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 3145728 z z) z)) z))) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 3145728 z z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z)) z) z)))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 3145728 z z) z)) z)) z)) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 4194304 z z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-4194304) z z) z)) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z)) z) z))))), .le⟩
def r4415 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z))) z))), .le⟩
def r4416 : Row := ⟨(n (-15) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z)) z) z))) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z)) z) z)))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z)) z) z) z)) z)), .le⟩
def r4417 : Row := ⟨(n (-15) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z))) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z)) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z)) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z)) z)) z))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z))) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 3145728 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z)) z)))) z)), .le⟩
def r4418 : Row := ⟨(n (-15) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z))) z) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z)) z) z)))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 4194304 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z)) z)) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z))) z) z) z))), .le⟩
def r4419 : Row := ⟨(n (-15) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z)) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 4194304 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z)) z)) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1048576 z z) z)) z)) z) z) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z)) z) z))))), .le⟩
def r4420 : Row := ⟨(n 10485745 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 10485760 z z) z)) z)))) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 16777216 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-3145728) z z) z)) z)) z)) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 3145728 z z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-4194304) z z) z)) z)))) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 18874368 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-5242880) z z) z)) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 20971520 z z) z)) z))) z)))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 35651584 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-5242880) z z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z)) z) z))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 4194304 z z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 4194304 z z) z)) z))) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-8388608) z z) z)) z)) z))) z))), .le⟩
def r4421 : Row := ⟨(n 10485745 (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z)))) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 16777216 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-3145728) z z) z)) z)) z)) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 3145728 z z) z)) z))) (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-4194304) z z) z)) z)))) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 18874368 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-5242880) z z) z)) z)) z)) (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 12582912 z z) z)) z))) z)))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 35651584 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-5242880) z z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z)) z) z))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 4194304 z z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 4194304 z z) z)) z))) z) z) z))), .le⟩
def r4422 : Row := ⟨(n (-15) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 10485760 z z) z)) z)))) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 16777216 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-3145728) z z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z)) z) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 3145728 z z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-8388608) z z) z)) z)) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 18874368 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-5242880) z z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 20971520 z z) z)) z))) z)))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 35651584 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-5242880) z z) z)) z)) z)) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 4194304 z z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 4194304 z z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-4194304) z z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-8388608) z z) z)) z)) z))) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-10485760) z z) z)) z)) z) z))))), .le⟩
def r4423 : Row := ⟨(n (-15) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z)))) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 16777216 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-3145728) z z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z)) z) z))) (n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n 3145728 z z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-8388608) z z) z)) z)) z)) z) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 18874368 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-5242880) z z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 12582912 z z) z)) z))) z)))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 35651584 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-5242880) z z) z)) z)) z)) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 4194304 z z) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 4194304 z z) z)) z))) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-4194304) z z) z)) z)) z)) z) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-10485760) z z) z)) z)) z) z))))), .le⟩
def r4424 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z))))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z) z) z))), .le⟩
def r4425 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z)))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z)) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z) z) (n 0 (n 0 (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z))) z) z)))), .le⟩
def r4426 : Row := ⟨(n (-1) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z) z) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z) z)) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z) z) z))), .le⟩
def r4427 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z)) z) z) z) z)) z), .eq⟩
def r4428 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z)) z) z) z) z))), .eq⟩
def r4429 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)))))) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z)) z) z) z)) z)), .eq⟩
def r4430 : Row := ⟨(n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z) z))) z), .eq⟩
def r4431 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z)) z)) (n 0 (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1) z z) z)) z)) z) z) z)) z)), .eq⟩
def r4432 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 z (n 0 (n (-1048575) z z) z)) z)))) z) z)) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)))) z))), .eq⟩
def r4433 : Row := ⟨(n (-1482999) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z)) z) z)) z) (n 0 z (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z)) z) z) z)))), .le⟩
def r4434 : Row := ⟨(n 1048574 (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 10485760 z z) z)) z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 6291456 z z) z)) z)) z) z)) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z)) z) z) z)))), .le⟩
def r4435 : Row := ⟨(n (-1069545) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z)) z) z)) z) (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-10485760) z z) z)) z)) z) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-6291456) z z) z)) z)) z) z)) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)))) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z)) z) z) z)))), .le⟩
def r4436 : Row := ⟨(n 0 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z) z) z) z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z)) z) z))) z)), .le⟩
def r4437 : Row := ⟨(n 57671610 (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 15 z z) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 10485760 z z) z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 33554432 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-6291456) z z) z)) z)) z)) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-14) z z) z)) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 8388608 z z) z)) z)) z) z) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 52428800 z z) z)) z)) z) z)) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-10485760) z z) z)) z)) z)) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-10) z z) z)) z) z)))))) (n 0 (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 31457280 z z) z)) z)) z) z)) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 71303168 z z) z)) z)) z) (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-10485760) z z) z)) z)) z)) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-10) z z) z)) z) z))))) (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 8388608 z z) z)) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-19) z z) z)) z) z)))) (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-10) z z) z)) z) z))))))), .le⟩
def r4438 : Row := ⟨(n 0 z (n 1 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z)) z) z))) z)), .eq⟩
def r4439 : Row := ⟨(n 2097152 (n 0 (n 1 z z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z)) z) z)))) z), .eq⟩
def r4440 : Row := ⟨(n 2097152 (n 0 (n 0 z (n 2 z z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z)) z)) z) z)) (n 1 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-1048576) z z) z)) z)) z) z)) (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z)) z) z))))), .eq⟩
def r4441 : Row := ⟨(n 1048576 (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z)) z) z))) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z)) z)) z) z)) (n 0 (n 4 z z) (n 1 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 4194304 z z) z)) z)) z)) (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-5242880) z z) z)) z)) z) z)) z))), .eq⟩
def r4442 : Row := ⟨(n (-5242874) (n (-1) z z) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)))) z))), .eq⟩
def r4443 : Row := ⟨(n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z))))) z) (n 0 z (n 0 z (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))) z)))), .eq⟩
def r4444 : Row := ⟨(n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z))))) (n 0 (n (-1) z z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z))) z)))), .eq⟩
def r4445 : Row := ⟨(n 0 (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)))) z) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)))))) z), .eq⟩
def r4446 : Row := ⟨(n 0 z (n 0 (n 0 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 1 z z) z)) z)) z) z) (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z)))) z) z)), .eq⟩
def r4447 : Row := ⟨(n 0 (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)))) z)) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1) z z) z)) z) z))))))), .eq⟩
def r4448 : Row := ⟨(n 11009985 (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-3) z z) z)) z) z)))))) (n 0 z (n 0 (n (-3) z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z)))) z))), .le⟩
def r4449 : Row := ⟨(n (-5518542) (n 0 z (n 0 z (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-2) z z) z)) z) z)))))) (n 0 z (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1 z z) z)) z) z)))) z))), .le⟩
def r4450 : Row := ⟨(n (-318677137914) (n 1206632 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1447522) z z) z)) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-100585) z z) z)) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-98975) z z) z)) z) z)))) z) (n 0 (n 1430426 z z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1367804 z z) z)) z) z))) z)))), .le⟩
def r4451 : Row := ⟨(n (-317864298651) (n 1199777 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1452164) z z) z)) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-100585) z z) z)) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-99229) z z) z)) z) z)))) z) (n 0 (n 1430426 z z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1367804 z z) z)) z) z))) z)))), .le⟩
def r4452 : Row := ⟨(n (-317196669767) (n 1192923 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1456806) z z) z)) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-100585) z z) z)) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-99484) z z) z)) z) z)))) z) (n 0 (n 1430426 z z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1367803 z z) z)) z) z))) z)))), .le⟩
def r4453 : Row := ⟨(n (-316674251295) (n 1186068 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-1461449) z z) z)) z) z)))) z) (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-100585) z z) z)) z) z)))) z)) (n 0 (n 0 (n 0 z (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n (-99739) z z) z)) z) z)))) z) (n 0 (n 1430425 z z) (n 0 (n 0 z (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 1367804 z z) z)) z) z))) z)))), .le⟩
def r4454 : Row := ⟨(n 1048575 (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z)) z)) z) z) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z)) z) z)) z))), .lt⟩
def r4455 : Row := ⟨(n 1048575 (n 0 (n 0 (n 1 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z)) z)) z) z) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z)) z) z)) z))), .eq⟩
def r4456 : Row := ⟨(n (-1048575) (n 0 (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 0 z (n 0 (n 2097152 z z) z)) z)) z)) z) z) z) (n 0 z (n 0 (n 0 z (n 0 (n 0 (n 0 z (n 0 (n 0 z (n 0 (n (-2097152) z z) z)) z)) z) z)) z))), .le⟩
end RowTable
namespace j2_I
open RowTable
def rows : Array Row := #[
  r1168,r183,r39,r479,r2604,r2605,r2606,r1207,r4,r1248,r1145,r1865,r1277,r1915,r1160,r2607,r401,r1106,r1983,r382,r1979,r1326,r1123,r8,r1898,r1924,r2608,r2609,r57,r2610,r2611,r2612,
  r1997,r274,r1101,r16,r125,r384,r148,r1262,r298,r239,r1225,r1290,r1919,r19,r2613,r2614,r2615,r2038,r2616,r182,r1878,r2617,r372,r126,r457,r1253,r1121,r2618,r1948,r99,r1866,r294,
  r2619,r2620,r2621,r2622,r2623,r185,r1861,r379,r1859,r194,r2624,r1090,r439,r266,r1088,r1954,r74,r2015,r1242,r1324,r9,r73,r2625,r404,r1103,r2626,r1223,r26,r1307,r2022,r132,r441,
  r463,r101,r2627,r2628,r63,r2629,r2630,r137,r331,r2631,r149,r172,r124,r134,r2632,r2633,r62,r1234,r2634,r2635,r482,r1222,r1982,r1879,r458,r1912,r2636,r2637,r481,r2638,r2639,r2640,
  r2641,r1914,r2045,r2642,r50,r2027,r2643,r2644,r1975,r2645,r2646,r18,r393,r1188,r2647,r2648,r186,r1923,r2649,r2650,r197,r193,r2651,r1343,r1868,r1267,r1074,r1108,r169,r1130,r1162,r1885,
  r1939,r2652,r2653,r1075,r140,r2654,r2655,r2656,r326,r2657,r1925,r110,r1315,r1896,r473,r2658,r2659,r2660,r395,r2661,r2662,r2011,r1293,r2023,r203,r1969,r70,r229,r293,r290,r2663,r2664,
  r2665,r2666,r160,r356,r1233,r1927,r221,r1871,r2667,r2668,r397,r1143,r2669,r1953,r2670,r1263,r1904,r2034,r1064,r215,r2671,r196,r1323,r1933,r2672,r2673,r357,r2674,r1173,r1259,r412,r2675,
  r184,r2676,r1183,r2032,r286,r21,r1221,r2042,r1875,r1167,r1930,r58,r2677,r2678,r1258,r1874,r2025,r2031,r319,r43,r36,r2679,r378,r2008,r2680,r1068,r426,r92,r2681,r296,r1071,r2682,
  r247,r2009,r1082,r385,r2683,r1321,r1945,r1931,r54,r2684,r2685,r2686,r2687,r2688,r2689,r1352,r267,r2690,r299,r252,r1274,r1959,r337,r1974,r2691,r1141,r55,r113,r1922,r430,r1329,r224,
  r2692,r2693,r1273,r2005,r241,r415,r450,r1876,r440,r2694,r295,r1967,r2695,r1148,r284,r2050,r389,r14,r452,r2028,r2696,r2697,r273,r1981,r2698,r1237,r1994,r1991,r135,r165,r1279,r363,
  r2699,r2700,r338,r2701,r373,r300,r324,r1971,r2024,r2702,r2703,r2704,r1227,r427,r263,r2705,r2706,r1905,r256,r2035,r1124,r2707,r1125,r2708,r323,r41,r83,r68,r381,r1261,r1172,r352,
  r368,r201,r11,r322,r394,r461,r233,r181,r1908,r178,r1951,r2048,r2709,r2710,r288,r2711,r1319,r1151,r168,r391,r2712,r22,r339,r2713,r1299,r2016,r35,r91,r1153,r1297,r1139,r2021,
  r2714,r1181,r85,r330,r1163,r1322,r1281,r1958,r2715,r2716,r380,r2002,r1903,r2717,r1174,r212,r2718,r27,r387,r383,r122,r1170,r2719,r174,r211,r2720,r2721,r342,r1987,r1165,r1255,r2049,
  r2722,r2723,r2724,r2725,r1976,r333,r127,r1093,r377,r1217,r159,r1246,r444,r2726,r1972,r109,r80,r1152,r2052,r1966,r2727,r56,r402,r218,r2728,r5,r2729,r2730,r2731,r449,r1218,r1354,
  r1311,r2732,r2733,r1942,r243,r2734,r114,r251,r454,r371,r1872,r219,r1902,r195,r1102,r1213,r1156,r1313,r1995,r223,r2735,r2736,r2737,r1269,r2738,r329,r1984,r405,r1873,r459,r2739,r1084,
  r2740,r2741,r2742,r1069,r2743,r2744,r236,r2745,r2746,r28,r2019,r466,r1977,r12,r1120,r1334,r2029,r111,r153,r1349,r3,r2747,r1335,r66,r1171,r232,r2748,r2749,r1205,r2750,r1043,r222,
  r2751,r304,r1159,r2752,r478,r1116,r1880,r2753,r435,r2754,r2755,r1089,r1862,r2756,r445,r318,r1289,r2757,r2758,r279,r202,r2759,r2760,r414,r399,r376,r89,r261,r2761,r2762,r2763,r100,
  r362,r301,r1287,r265,r163,r1,r1158,r1921,r2764,r23,r280,r167,r2765,r2766,r121,r1113,r2767,r453,r208,r244,r1317,r1254,r1310,r2768,r1184,r1928,r1336,r2769,r248,r418,r1177,r37,
  r166,r1236,r228,r242,r2770,r2037,r2771,r175,r61,r2772,r81,r1232,r1328,r1996,r1291,r2773,r2774,r2775,r257,r321,r289,r312,r1078,r2776,r2777,r130,r206,r1176,r1192,r1094,r1992,r308,
  r104,r1147,r152,r1985,r2778,r471,r20,r1178,r29,r2779,r1837,r129,r2780,r2781,r2782,r416,r2783,r237,r1079,r1283,r1268,r2784,r150,r2785,r1963,r2786,r1140,r456,r2787,r2788,r112,r2789,
  r1340,r1285,r269,r2790,r431,r1917,r2791,r1275,r1216,r314,r328,r1104,r1986,r2010,r162,r231,r1256,r443,r1111,r2047,r1247,r227,r94,r1943,r367,r1081,r313,r1107,r1265,r225,r1095,r1907,
  r1270,r2792,r209,r2043,r2793,r2794,r396,r117,r46,r1286,r1999,r1956,r238,r278,r1934,r392,r1185,r2795,r1219,r198,r1119,r2796,r189,r1211,r1271,r24,r250,r1877,r1993,r1910,r2797,r78,
  r428,r2798,r2799,r2800,r424,r1149,r154,r1937,r2801,r2802,r1100,r349,r158,r1294,r64,r76,r48,r1229,r1179,r217,r2803,r95,r1257,r136,r10,r1186,r467,r2804,r2805,r1243,r2806,r1272,
  r2807,r2808,r1835,r1331,r1327,r2809,r2053,r2810,r1929,r146,r2017,r468,r2811,r360,r2812,r336,r1083,r1320,r1073,r97,r2813,r0,r2814,r1284,r2815,r422,r1155,r1938,r1309,r2816,r120,r2817,
  r2818,r1112,r2819,r434,r1239,r1860,r448,r1838,r2820,r1978,r177,r2821,r2822,r1278,r472,r1918,r1202,r375,r1333,r2823,r2006,r2824,r207,r2825,r2826,r310,r275,r118,r2827,r1118,r1839,r2004,
  r413,r246,r2828,r2829,r1941,r1292,r2830,r1072,r425,r2831,r437,r2832,r2833,r1105,r1065,r1150,r432,r2834,r370,r259,r1916,r436,r1346,r15,r1096,r281,r1337,r2041,r205,r477,r53,r429,
  r364,r2835,r119,r2836,r2837,r31,r86,r1070,r277,r156,r141,r1066,r262,r1841,r1260,r1157,r1962,r2838,r170,r2839,r2840,r1091,r2841,r40,r2842,r1252,r1215,r2843,r332,r1300,r2844,r151,
  r2845,r462,r1350,r2846,r1936,r1869,r2847,r2848,r1314,r1085,r423,r1330,r2849,r2850,r311,r2851,r2852,r2853,r88,r1970,r335,r1355,r2854,r1840,r1115,r1144,r398,r191,r220,r2855,r142,r1944,
  r1214,r2856,r2014,r144,r465,r2857,r1856,r6,r96,r2858,r1122,r1957,r287,r106,r2859,r98,r254,r282,r407,r7,r470,r1164,r2860,r2861,r258,r1161,r2862,r408,r1206,r1298,r188,r316,
  r72,r1180,r411,r2863,r1266,r1303,r1909,r2000,r255,r1203,r351,r2864,r1863,r60,r2865,r455,r420,r2866,r2867,r1940,r1053,r2868,r409,r1110,r1949,r302,r123,r1339,r355,r200,r32,r84,
  r1220,r1244,r67,r1932,r1305,r2869,r1296,r2870,r2871,r139,r1182,r1114,r138,r1080,r108,r291,r1947,r1961,r2872,r2873,r2051,r2874,r1092,r1210,r2875,r2044,r51,r2876,r1224,r1138,r2877,r2878,
  r1169,r190,r1228,r192,r334,r173,r283,r1857,r1870,r2879,r2880,r2881,r1302,r1881,r2882,r2883,r2030,r1864,r438,r30,r1858,r226,r1251,r1204,r249,r1342,r1240,r2884,r340,r71,r2885,r187,
  r1973,r2036,r1920,r475,r1209,r1960,r361,r2886,r306,r2887,r327,r2888,r1154,r1230,r421,r353,r1098,r1288,r2889,r325,r1348,r2890,r433,r1935,r410,r253,r2891,r2892,r447,r1926,r1087,r276,
  r386,r2893,r2894,r1212,r1899,r1988,r358,r2895,r116,r1067,r1911,r1146,r2896,r476,r1347,r2897,r2898,r2899,r2900,r2901,r271,r260,r320,r1344,r406,r155,r1077,r483,r400,r1249,r102,r2902,
  r230,r49,r460,r469,r303,r2903,r1208,r1980,r2904,r2905,r2906,r341,r2907,r210,r1998,r2908,r2909,r315,r82,r52,r1245,r107,r1238,r2910,r2911,r133,r115,r1166,r33,r1304,r2912,r365,
  r2913,r2914,r131,r2915,r1099,r2916,r374,r1833,r1884,r1316,r1306,r1897,r1836,r2917,r347,r105,r2918,r90,r2919,r2012,r2920,r2921,r480,r77,r1231,r1142,r442,r1341,r1946,r1968,r1900,r2922,
  r1276,r93,r1913,r264,r2018,r1191,r2923,r1097,r1264,r1282,r204,r1175,r1834,r1965,r1964,r47,r1226,r199,r1076,r345,r1842,r366,r2924,r1901,r103,r464,r2,r235,r1280,r1295,r157,r1301,
  r1843,r1906,r161,r2001,r2925,r1241,r2926,r87,r1086,r42,r13,r1351,r344,r1832,r179,r1117,r1250,r2927,r1952,r272,r147,r2928,r2929,r2930,r59,r2931,r2932,r2933,r2934,r2935,r2936,r2937,
  r2938,r2939,r2940,r2941,r2942,r2943,r2944,r2945,r2946,r2947,r2948,r2949,r2950,r2951,r2952,r2953,r2954,r2955,r2956,r2957,r2958,r2959,r2960,r2961,r2962,r2963,r2964,r2965,r2966,r2967,r2968,r2969,
  r2970,r2971,r2972,r2973,r2974,r2975,r2976,r2977,r2978,r2979,r2980,r2981,r2982,r2983,r2984,r2985,r2986,r2987,r2988,r2989,r2990,r2991,r2992,r2993,r2994,r2995,r2996,r2997,r2998,r2999,r3000,r3001,
  r3002,r3003,r3004,r3005,r3006,r3007,r3008,r3009,r3010,r3011,r3012,r3013,r3014,r3015,r3016,r3017,r3018,r3019,r3020,r3021,r3022,r3023,r3024,r3025,r3026,r3027,r3028,r3029,r3030,r3031,r3032,r3033,
  r3034,r629,r3035,r3036,r3037,r3038,r3039,r3040,r3041,r633,r3042,r3043,r636,r3044,r3045,r3046,r3047,r3048,r640,r3049,r3050,r643,r3051,r3052,r3053,r3054,r3055,r647,r3056,r3057,r650,r3058,
  r3059,r3060,r3061,r654,r3062,r3063,r657,r3064,r3065,r3066,r3067,r3068,r660,r3069,r3070,r663,r3071,r3072,r3073,r3074,r666,r3075,r3076,r669,r3077,r3078,r3079,r672,r3080,r3081,r3082,r3083,
  r3084,r3085,r3086,r679,r3087,r3088,r3089,r3090,r3091,r3092,r3093,r686,r3094,r3095,r3096,r3097,r3098,r3099,r693,r3100,r3101,r3102,r3103,r3104,r3105,r3106,r699,r3107,r3108,r3109,r3110,r3111,
  r3112,r3113,r705,r3114,r3115,r3116,r3117,r3118,r3119,r711,r3120,r3121,r3122,r3123,r3124,r3125,r3126,r718,r3127,r3128,r3129,r3130,r3131,r3132,r3133,r3134,r725,r3135,r3136,r3137,r3138,r3139,
  r3140,r3141,r732,r3142,r3143,r3144,r3145,r3146,r3147,r3148,r3149,r739,r3150,r3151,r3152,r3153,r3154,r3153,r3155,r3156,r746,r3157,r3158,r3159,r3160,r3161,r3160,r3162,r3163,r3164,r3165,r3166,
  r3167,r3168,r3167,r3169,r3170,r3171,r3172,r3173,r3174,r3175,r3176,r3177,r3178,r3179,r3180,r3181,r3182,r3183,r3184,r3185,r3186,r3187,r3188,r3189,r3190,r3191,r3192,r3193,r3194,r3195,r3196,r3197,
  r3198,r3199,r3200,r3201,r3202,r3203,r3204,r3205,r3206,r3207,r3208,r3209,r3210,r3211,r3212,r3213,r3214,r3215,r3216,r3217,r3218,r3219,r3220,r3221,r3222,r3223,r3224,r3225,r3226,r3227,r3228,r3229,
  r3230,r3231,r3232,r3233,r3234,r3235,r3236,r3237,r3238,r3239,r3240,r3241,r3242,r3243,r3244,r3245,r3246,r3247,r3248,r3249,r3250,r3251,r3252,r3253,r3254,r3255,r3256,r3257,r3258,r3259,r3260,r3261,
  r3262,r3263,r3264,r3265,r3266,r3267,r3268,r3269,r3270,r3271,r3272,r3273,r3274,r3275,r3276,r3277,r3278,r3279,r3280,r3281,r3282,r3283,r3284,r3285,r3286,r3287,r3288,r3289,r3290,r3291,r3292,r3293,
  r3294,r3295,r3296,r3297,r3298,r3299,r3300,r3301,r3302,r3303,r3304,r3305,r3306,r3307,r3308,r3309,r3310,r3311,r3312,r3313,r3314,r3315,r3316,r3317,r3318,r3319,r3320,r3321,r3322,r3323,r3324,r3325,
  r3326,r3327,r3328,r3329,r3330,r3331,r3332,r3333,r3334,r3335,r3336,r3337,r3338,r3339,r3340,r3341,r3342,r3343,r3344,r3345,r3346,r3347,r3348,r3349,r3350,r3351,r3352,r3353,r3354,r3355,r3356,r3357,
  r3358,r3359,r3360,r3361,r3362,r3363,r3364,r3365,r3366,r3367,r3368,r3369,r3370,r3371,r3372,r3373,r3374,r3375,r3376,r3377,r3378,r3379,r3380,r3381,r3382,r3383,r3384,r3385,r3386,r3387,r3388,r3389,
  r3390,r3391,r3392,r3393,r3394,r3395,r3396,r3397,r3398,r3399,r3400,r3401,r3402,r3403,r3404,r3405,r3406,r3407,r3408,r3409,r3410,r3411,r3412,r3413,r3414,r3415,r3416,r3417,r3418,r3419,r3420,r3421,
  r3422,r3423,r3424,r3425,r3426,r3427,r3428,r3429,r3430,r3431,r3432,r3433,r3434,r3435,r3436,r3437,r3438,r3439,r3440,r3441,r3442,r3443,r3444,r3445,r3446,r3447,r3448,r3449,r3450,r3451,r3452,r3453,
  r3454,r3455,r3456,r3457,r3458,r3459,r3460,r3461,r3462,r3463,r3464,r3465,r3466,r3467,r3468,r3469,r3470,r3471,r3472,r3473,r3474,r3475,r3476,r3477,r3478,r3479,r3480,r3481,r3482,r3483,r3484,r3485,
  r3486,r3487,r3488,r3489,r3490,r3491,r3492,r3493,r3494,r3495,r3496,r3497,r3498,r3499,r3500,r3501,r3502,r3503,r3504,r3505,r3506,r3507,r3508,r3509,r3510,r3511,r3512,r3513,r3514,r3515,r3516,r1439,
  r3517,r3518,r3519,r3520,r3521,r3522,r3523,r1445,r1446,r1447,r3524,r3525,r3526,r3527,r1452,r1453,r1454,r3528,r3529,r3530,r3531,r3532,r1459,r1460,r1461,r3533,r3534,r1462,r3535,r3536,r1466,r3537,
  r3538,r3539,r3540,r1468,r3541,r1472,r1473,r1474,r3542,r3543,r3544,r3545,r3546,r1479,r1480,r1481,r3547,r3548,r3549,r3550,r3551,r1486,r1487,r1488,r3552,r3553,r3554,r3555,r1492,r3556,r3557,r3558,
  r3559,r3560,r3561,r3562,r1497,r1498,r1499,r3563,r3564,r3565,r3566,r3567,r3568,r1503,r1504,r1505,r3569,r3570,r3571,r3572,r3573,r1509,r1510,r1511,r3574,r1512,r3575,r3576,r3577,r3578,r3579,r3580,
  r3581,r3582,r3583,r3584,r3583,r3585,r3586,r3587,r3588,r3589,r3590,r3591,r3592,r3591,r3593,r3594,r3595,r3596,r3597,r3598,r3599,r3598,r3600,r3601,r3602,r3603,r3604,r3605,r3606,r3607,r3608,r3609,
  r3610,r3611,r3612,r3613,r3614,r3615,r3616,r3617,r3618,r3619,r3620,r3621,r3622,r3623,r3624,r3625,r3626,r3627,r3628,r3629,r3630,r3631,r3632,r3633,r3634,r3635,r3636,r3637,r3638,r3639,r3640,r3641,
  r3642,r3643,r3644,r3645,r3646,r3647,r3648,r3649,r3650,r3651,r3652,r3653,r3654,r3655,r3656,r3657,r3658,r3659,r3660,r3661,r3662,r3663,r3664,r3665,r3666,r3667,r3668,r3669,r3670,r3671,r3672,r3673,
  r3674,r3675,r3676,r3677,r3678,r3679,r3680,r3681,r3682,r3683,r3684,r3685,r3686,r3687,r3688,r3689,r3690,r3691,r3692,r3693,r3694,r3695,r3696,r3697,r3698,r3699,r3700,r3701,r3702,r3703,r3704,r3705,
  r3706,r3707,r3708,r3709,r3710,r3711,r3712,r3713,r3714,r3715,r3716,r3717,r3718,r3719,r3720,r3721,r3722,r3723,r3724,r3725,r3726,r3727,r3728,r3729,r3730,r3731,r3732,r3733,r3734,r3735,r3736,r3737,
  r3738,r3739,r3740,r3741,r3742,r3743,r3744,r3745,r3746,r3747,r3748,r3749,r3750,r3751,r3752,r3753,r3754,r3755,r3756,r3757,r3758,r3759,r3760,r3761,r3762,r3763,r3764,r3765,r3766,r3767,r3768,r3769,
  r3770,r3771,r3772,r3773,r3774,r3775,r3776,r3777,r3778,r3779,r3780,r3781,r3782,r3783,r3784,r3785,r3786,r3787,r3788,r3789,r3790,r3791,r3792,r3793,r3794,r3795,r3796,r3797,r3798,r3799,r3800,r3801,
  r3802,r3803,r3804,r3805,r3806,r3807,r3808,r3809,r3810,r3811,r3812,r3813,r3814,r3815,r3816,r3817,r3818,r3819,r3820,r3821,r3822,r3823,r3824,r3825,r3826,r3827,r3828,r3829,r3830,r3831,r3832,r3833,
  r3834,r3835,r3836,r3837,r3838,r3839,r3840,r3841,r3842,r3843,r3844,r3845,r3846,r3847,r3848,r3849,r3850,r3851,r3852,r3853,r3854,r3855,r3856,r3857,r3858,r3859,r3860,r3861,r3862,r3863,r3864,r3865,
  r3866,r3867,r3868,r3869,r3870,r3871,r3872,r3873,r3874,r3875,r3876,r3877,r3878,r3879,r3880,r3881,r3882,r3883,r3884,r3885,r3886,r3887,r3888,r3889,r3890,r3891,r3892,r3893,r3894,r3895,r3896,r3897,
  r3898,r3899,r3900,r3901,r3902,r3903,r3904,r3905,r3906,r3907,r3908,r3909,r3910,r3911,r3912,r3913,r3914,r3915,r3916,r3917,r3918,r3919,r3920,r3921,r3922,r3923,r3924,r3925,r3926,r3927,r3928,r3929,
  r3930,r3931,r3932,r3933,r3934,r3935,r3936,r3937,r3938,r3939,r3940,r3941,r3942,r3943,r3944,r3945,r3946,r3947,r3948,r3949,r3950,r3951,r3952,r3953,r3954,r3955,r3956,r3957,r3958,r3959,r3960,r3961,
  r3962,r3963,r3964,r3965,r3966,r3967,r3968,r3969,r3970,r3971,r3972,r3973,r3974,r3975,r3976,r3977,r3978,r3979,r3980,r3981,r3982,r3983,r3984,r3985,r3986,r3987,r3988,r3989,r3990,r3991,r3992,r3993,
  r3994,r3995,r3996,r3997,r3998,r3999,r4000,r4001,r4002,r4003,r4004,r4005,r4006,r4007,r4008,r4009,r4010,r4011,r4012,r4013,r4014,r4015,r4016,r4017,r4018,r4019,r4020,r4021,r4022,r4023,r4024,r4025,
  r4026,r4027,r4028,r4029,r4030,r4031,r4032,r4033,r4034,r4035,r4036,r4037,r4038,r4039,r4040,r4041,r4042,r4043,r4044,r4045,r4046,r4047,r4048,r4047,r4049,r4050,r4051,r4052,r4053,r4054,r4055,r4056,
  r4055,r4057,r4058,r4059,r4060,r4061,r4062,r4063,r4062,r4064,r4065,r4066,r4067,r4068,r4069,r4070,r4071,r4072,r4073,r4074,r4075,r4076,r4077,r4078,r4079,r4080,r4081,r4082,r4083,r4084,r4085,r4086,
  r4087,r4088,r4089,r4090,r4091,r4092,r4093,r4094,r4095,r4096,r4097,r4098,r4099,r4100,r4101,r4102,r4103,r4104,r4105,r4106,r4107,r4108,r4109,r4110,r4111,r4112,r4113,r4114,r4115,r4116,r4117,r4118,
  r4119,r4120,r4121,r4122,r4123,r4124,r4125,r4126,r4127,r4128,r4129,r4130,r4131,r4132,r4133,r4134,r4135,r4136,r4137,r4138,r4139,r4140,r4141,r4142,r4143,r4144,r4145,r4146,r4147,r4148,r4149,r4150,
  r4151,r4152,r4153,r4154,r4155,r4156,r4157,r4158,r4159,r4160,r4161,r4162,r4163,r4164,r4165,r4166,r4167,r4168,r4169,r4170,r4171,r4172,r4173,r4174,r4175,r4176,r4177,r4178,r4179,r4180,r4181,r4182,
  r4183,r4184,r4185,r4186,r4187,r4188,r4189,r4190,r4191,r4192,r4193,r4194,r4195,r4196,r4197,r4198,r4199,r4200,r4201,r4202,r4203,r4204,r4205,r4206,r4207,r4208,r4209,r4210,r4211,r4212,r4213,r4214,
  r4215,r4216,r4217,r4218,r4219,r4220,r4221,r4222,r4223,r4224,r4225,r4226,r4227,r4228,r4229,r4230,r4231,r4232,r4233,r4234,r4235,r4236,r4237,r4238,r4239,r4240,r4241,r4242,r4243,r4244,r4245,r4246,
  r4247,r4248,r4249,r4250,r4251,r4252,r4253,r4254,r4255,r4256,r4257,r4258,r4259,r4260,r4261,r4262,r4263,r4264,r4265,r4266,r4267,r4268,r4269,r4270,r4271,r4272,r4273,r4274,r4275,r4276,r4277,r4278,
  r4279,r4280,r4281,r4282,r4283,r4284,r4285,r4286,r4287,r4288,r4289,r4290,r4291,r4292,r4293,r4294,r4295,r4296,r4297,r4298,r4299,r4300,r4301,r4302,r4303,r4304,r4305,r4306,r4307,r4308,r4309,r4310,
  r4311,r4312,r4313,r4314,r4315,r4316,r4317,r4318,r4319,r4320,r4321,r4322,r4323,r886,r887,r4324,r889,r4325,r4326,r4327,r4328,r4329,r4330,r4331,r898,r899,r4332,r4333,r4334,r4335,r4336,r905,
  r906,r907,r4337,r4338,r4339,r4340,r4341,r4342,r4343,r4344,r4345,r4346,r4347,r4348,r4349,r4350,r4351,r4352,r4353,r4354,r4355,r4356,r4357,r4358,r4359,r4360,r4361,r4362,r4363,r4364,r4365,r4366,
  r4367,r4368,r4369,r4370,r4371,r4372,r4373,r4374,r4375,r4376,r4377,r4378,r4379,r4380,r4381,r4382,r4383,r4384,r4385,r4386,r4387,r4388,r4389,r4390,r4391,r4392,r4393,r4394,r4395,r4396,r4397,r4398,
  r4399,r4400,r4401,r4402,r4403,r4404,r4405,r4406,r4407,r4408,r4409,r4410,r4411,r4412,r4413,r4414,r4415,r4416,r4417,r4418,r4419,r4420,r4421,r4422,r4423,r4424,r4425,r4426,r4427,r4428,r4429,r4430,
  r4431,r4432,r4433,r4434,r4435,r4436,r4437,r4438,r4439,r4440,r4441,r4442,r4443,r4444,r4445,r4446,r4447,r4448,r4449,r4450,r4451,r4452,r4453,r1025,r1026,r1027,r1028,r4454,r4455,r4456,r1032,r1033,
  r1034,r1035,r1036,r1037,r1038,r1039,r1040,r1041,r1042
]
def Holds (x : ℕ → ℚ) (i : ℕ) : Prop := (sourceRow rows i).Holds x
def active0_0 (i : ℕ) : Bool := (i < 2809) || [2809,2810,2811,2812].contains i
def active0_1 (i : ℕ) : Bool := (i < 2809) || [2809,2810,2813].contains i
def active1_0 (i : ℕ) : Bool := (i < 2809) || [2811,2812,2814,2815,2816,2817].contains i
def active1_1 (i : ℕ) : Bool := (i < 2809) || [2809,2813,2814,2815,2816,2817].contains i
def active2_0 (i : ℕ) : Bool := (i < 2809) || [2811,2812,2816,2817,2818,2819,2820].contains i
def active2_1 (i : ℕ) : Bool := (i < 2809) || [2809,2813,2816,2817,2818,2819,2820].contains i
def active3_0 (i : ℕ) : Bool := (i < 2809) || [2811,2812,2814,2815,2821,2822].contains i
def active3_1 (i : ℕ) : Bool := (i < 2809) || [2809,2813,2814,2815,2821,2822].contains i
def active4_0 (i : ℕ) : Bool := (i < 2809) || [2811,2812,2818,2819,2820,2821,2822].contains i
def active4_1 (i : ℕ) : Bool := (i < 2809) || [2809,2813,2818,2819,2820,2821,2822].contains i
def active5_0 (i : ℕ) : Bool := (i < 2809) || [2811,2812,2814,2815,2823,2824].contains i
def active5_1 (i : ℕ) : Bool := (i < 2809) || [2809,2813,2814,2815,2823,2824].contains i
def active6_0 (i : ℕ) : Bool := (i < 2809) || [2811,2812,2818,2819,2820,2823,2824].contains i
def active6_1 (i : ℕ) : Bool := (i < 2809) || [2809,2813,2818,2819,2820,2823,2824].contains i
def active (branch : Fin 14) : ℕ → Bool := ![active0_0, active0_1, active1_0, active1_1, active2_0, active2_1, active3_0, active3_1, active4_0, active4_1, active5_0, active5_1, active6_0, active6_1] branch
def Satisfies (branch : Fin 14) (x : ℕ → ℚ) : Prop := ∀ i, active branch i = true → Holds x i
def common (i : ℕ) : Bool := i < 2809
def CommonSatisfies (x : ℕ → ℚ) : Prop := ∀ i, common i = true → Holds x i
def mw0 : ℤ := 203712236243212563090925080614357760000000
def mw1 : ℤ := 3463108016134613572545726370444081920000
def mw2 : ℤ := 383233644432543634314802807905760536000
def mw3 : ℤ := 6051526617899933202319793176000265208000
def mw4 : ℤ := 45339251123904063228581086467863915529600
def mw5 : ℤ := 29228159640018989645127549154775896185600
def mw6 : ℤ := 5176837203530639259548133611112366576000
def mw7 : ℤ := 10353674407061278519096267222224733152000
def mw8 : ℤ := 2603909219729647251759105900227900076000
def mw9 : ℤ := 89332361853530722073790847762780320134400
def mw10 : ℤ := 49414949161673220336124078216396917062400
def mw11 : ℤ := 35038504633832560851639113865669534720000
def mw12 : ℤ := 19875221593502492842215451391069195529600
def mw13 : ℤ := 3379076718684288390270719774690659344000
def mw14 : ℤ := 8856936015697733336035041093340120185600
def mw15 : ℤ := 19042547827858361490581295124058008185600
def mw16 : ℤ := 39413771452179617799673803185493784185600
def mw17 : ℤ := 385143446647323752093780230536520140000
def mw18 : ℤ := 20707348814122557038192534444449466304000
def mw19 : ℤ := 2651660906356840404975829582047691424625
def mw20 : ℤ := 2253093769184868758162769605836857930240
def mw21 : ℤ := 30480491377604915957067711014787814932480
def mw22 : ℤ := 51007544097371452796586076835958420201600
def mw23 : ℤ := 215499535512835450022773733091406035888000
def mw24 : ℤ := 4756680716279013348173100632345253696000
def mw25 : ℤ := 28891487905193621760370449558131289312000
def mw26 : ℤ := 13976887508868291965446267523214161874000
def mw27 : ℤ := 34977390962959597082711836341485227392000
def mw28 : ℤ := 71634861329901630655266731384407989734400
def mw29 : ℤ := 420889692771178330133239615730413584000
def mw30 : ℤ := 128746133305710339873464650948274104320000
def mw31 : ℤ := 84158617597977190126938423928806549600000
def mw32 : ℤ := 46667926920366958047092299405241683344000
def mw33 : ℤ := 836796513282386843982424988880763632000
def mw34 : ℤ := 185278825266154866288234997382266062192000
def mw35 : ℤ := 10294687613745315089045635312375400275200
def mw36 : ℤ := 101856118121606281545462540307178880000000
def mw37 : ℤ := 175172151945538483001886476820286237824000
def mw38 : ℤ := 145043112205167344920738657397422725120000
def mw39 : ℤ := 8686933185961644568902417993443521211520
def mw40 : ℤ := 28040989318878209309465837346566345664000
def mw41 : ℤ := 33019207092071716320000319004079713424000
def mw42 : ℤ := 4272115213156371699938436929560365936000
def mw43 : ℤ := 7812364259927201794536976841560620096000
def mw44 : ℤ := 1224430531297445884259353535484895911744
def mw45 : ℤ := 306161666252877201226389940218825956976000
def mw46 : ℤ := 1292673030250886633036023225177552617600
def mw47 : ℤ := 28970972941761933784225256240500269513600
def mw48 : ℤ := 30893507171307252348395861688798270873600
def mw49 : ℤ := 2702582334159953337006272736150479616000
def mw50 : ℤ := 100526349235095252415637180942539279046400
def mw51 : ℤ := 10389324048403840717637179111332245760000
def mw52 : ℤ := 25545514424898855411602005109040463104000
def mw53 : ℤ := 273381821038391259668021458184468113920000
def mw54 : ℤ := 41088758050255973975439588759915960192000
def mw55 : ℤ := 55524862936064691383127340498581803529600
def mw56 : ℤ := 2298838159071306351277210279940496768000
def mw57 : ℤ := 40821932285210824642039822805240532201600
def mw58 : ℤ := 90420222459502936284945733594190371248000
def mw59 : ℤ := 30312380752990029387929651995416434688000
def mw60 : ℤ := 1000736360544781716184169458518032496000
def mw61 : ℤ := 2974900462647716927823520644472959345600
def mw62 : ℤ := 1716863221799767418742267626523890160000
def mw63 : ℤ := 125573315226222304203323492817705482208000
def mw64 : ℤ := 49342196566083190093317764301936045513600
def mw65 : ℤ := 6943404252202248205102249544565000276000
def mw66 : ℤ := 61113670872963768927277524184307328000000
def mw67 : ℤ := 797660725039829192352903518780594604000
def mw68 : ℤ := 4854362403330061995228995035754597376000
def mw69 : ℤ := 38124745012917231182466628836977054784000
def mw70 : ℤ := 7234538652174251658617656375342774538400
def mw71 : ℤ := 12754083590793799887517667755463915424000
def mw72 : ℤ := 265834282685580234205502683947706158912000
def mw73 : ℤ := 31753644824410758271797946940763015840000
def mw74 : ℤ := 16678939342413028603069490975300541600000
def mw75 : ℤ := 1952096376328269137291026802769967730250
def mw76 : ℤ := 191188479975137003619253388069959200134400
def mw77 : ℤ := 17733150164971653617065028267479843008000
def mw78 : ℤ := 11018285577804759506180410297729075344000
def mw79 : ℤ := 59527808378243818247864018332653933513600
def mw80 : ℤ := 14233845962470410690321316794297331910400
def mw81 : ℤ := 40742447248642512618185016122871552000000
def mw82 : ℤ := 8148489449728502523637003224574310400000
def mw83 : ℤ := 181082353199544687488561940721610292336000
def mw84 : ℤ := 1685455333917441874366511604479567760000
def mw85 : ℤ := 106745211791443383059644742241923466240000
def mw86 : ℤ := 216828211309298344841284946028783803702400
def mw87 : ℤ := 1793667607904757055890922384344729739200
def mw88 : ℤ := 1039507399055586687869216489989797360000
def mw89 : ℤ := 181711314728945606277105171908007121920000
def mw90 : ℤ := 16296978899457005047274006449148620800000
def mw91 : ℤ := 32222182967770147166907074626176038688000
def mw92 : ℤ := 1035926814469582574931228852566783232000
def mw93 : ℤ := 77897012736451443968931114263422727952000
def mw94 : ℤ := 3190133619568708738003886762420842521600
def mw95 : ℤ := 20114036926064200448190215147160149328000
def mw96 : ℤ := 79855196607339324731642631600828241920000
def mw97 : ℤ := 14725848277431228154435246764910386576000
def mw98 : ℤ := 629689073101787404839984490256166576000
def mw99 : ℤ := 217972092780237442507289836257362803200000
def mw100 : ℤ := 18785361129601305629679002209782381513600
def mw101 : ℤ := 36482315108206329892546045374523795344000
def mw102 : ℤ := 119311710364696558045316183152321660560000
def mw103 : ℤ := 1328675796462894818511212937377767814400
def mw104 : ℤ := 155058115019474282553696261673126088496000
def mw105 : ℤ := 1921987684521251408513532234667084790400
def mw106 : ℤ := 44332875412429134042662570668699607520000
def mw107 : ℤ := 45082064425647007367678793553588288857600
def mw108 : ℤ := 22036571155609519012360820595458150688000
def mw109 : ℤ := 45061146656998618955712627831895936512000
def mw110 : ℤ := 30149410963995459337456911930924948480000
def mw111 : ℤ := 24937560719860517918627525571581989164000
def mw112 : ℤ := 2191894826851840381326106042904862768000
def mw113 : ℤ := 235613572438899650470963948238566185216000
def mw114 : ℤ := 14782415687422178764942324375710251529600
def mw115 : ℤ := 81642771480373514972765499183219231264000
def mw116 : ℤ := 32869469282324590305066152594595815301600
def mw117 : ℤ := 4216454001119630404657315657008275511744
def mw118 : ℤ := 108117722983132027703469849972562701648000
def mw119 : ℤ := 135679442001814620334014940166054390006400
def mw120 : ℤ := 59112198151874205494909185267271263008000
def mw121 : ℤ := 60440873948337100313420398204649030822400
def mw122 : ℤ := 68447311377719421198550827086424207360000
def mw123 : ℤ := 39016236028722407771162121483399465346800
def mw124 : ℤ := 64044580671912989678748208781646400272000
def mw125 : ℤ := 69713420190404446402410272363371821513600
def mw126 : ℤ := 3870168716770604390579199879743128944000
def mw127 : ℤ := 60298821927990918674913823861849896960000
def mw128 : ℤ := 3764130109617419258761914077981176185600
def mw129 : ℤ := 277269631802659512310362417447063751094400
def mw130 : ℤ := 51169420796317888535744670473188073270400
def mw131 : ℤ := 20371223624321256309092508061435776000000
def mw132 : ℤ := 22887069741924931463265432807023094336000
def mw133 : ℤ := 957058221228229395202514367178551351744
def mw134 : ℤ := 1271810063979640885541316197471027566560
def mw135 : ℤ := 23958558840130770420874352830125235478400
def mw136 : ℤ := 29945698727752246774365986850310590720000
def mw137 : ℤ := 8866575082485826808532514133739921504000
def mw138 : ℤ := 3185239557307743753256458440362180512000
def mw139 : ℤ := 75381166618847768814758189517835409616000
def mw140 : ℤ := 40620219906896585080330461074502937344000
def mw141 : ℤ := 57782975810387243520740899116262578624000
def mw142 : ℤ := 3565223090488732412434101103650346848000
def mw143 : ℤ := 53199450494914960851195084802439529024000
def mw144 : ℤ := 17824820671281099270455944553756304000000
def mw145 : ℤ := 5153919576953277846200404539543251328000
def mw146 : ℤ := 205986174080277423326427531826715528496000
def mw147 : ℤ := 148203198269890179805686632710452949872000
def mw148 : ℤ := 1680496470890247366328675818618908496000
def mw149 : ℤ := 49599383264340245954220057216211672185600
def mw150 : ℤ := 35466300329943307234130056534959686016000
def mw151 : ℤ := 5259361030432764668856267361269242904576
def mw152 : ℤ := 205392862192219066736425212529426211520000
def mw153 : ℤ := 125814676961737051966336893137304115478400
def mw154 : ℤ := 4382595904309945374008820345946108706880
def mw155 : ℤ := 65453288049968263676771301615024064857600
def mw156 : ℤ := 11628717367668128761736392246991364184800
def mw157 : ℤ := 4847201234158053769353019760908569120000
def mw158 : ℤ := 1575474485886845396022316174927805088000
def mw159 : ℤ := 41364406169922570974871996759622263036000
def mw160 : ℤ := 59111651606850138339252112053640346438400
def mw161 : ℤ := 59784995076500874108766311246929560185600
def mw162 : ℤ := 26296703296045701737999791343805907344000
def mw163 : ℤ := 2971652246197863264088869613461943824000
def mw164 : ℤ := 88003686057067827255279634825402552320000
def mw165 : ℤ := 904182811027275657796975519812565070400
def mw166 : ℤ := 154464803131415925963693942375836771520000
def mw167 : ℤ := 49005524831257822208560664705291438640000
def mw168 : ℤ := 7383628819869500115996061154785491852000
def mw169 : ℤ := 2084179889004307732983254499765494242560
def mw170 : ℤ := 1771000481130093088886018535689784585600
def mw171 : ℤ := 311829959226344590794394930586920461648000
def mw172 : ℤ := 75373527409988648343642279827312371200000
def mw173 : ℤ := 262824434395086768585834265881629023008000
def mw174 : ℤ := 3863529880500178266871325982026678892000
def mw175 : ℤ := 55267129692783568366567974370675260288000
def mw176 : ℤ := 91748898255965831103456946531568139062400
def mw177 : ℤ := 297384215273747779914209705807854816992000
def mw178 : ℤ := 110004607571334784069099543531753190400000
def mw179 : ℤ := 106787954096620998573644490607923100694400
def mw180 : ℤ := 245720245759516033757312468800546009584000
def mw181 : ℤ := 34320965546099303722400676170134840185600
def mw182 : ℤ := 76595800827447923722187830310998517760000
def mw183 : ℤ := 69970606888661502263312565277647448185600
def mw184 : ℤ := 98596722341714880536007739017349155840000
def mw185 : ℤ := 282938471321150969034024481028789172336000
def mw186 : ℤ := 301086685167468168248387269148020769280000
def mw187 : ℤ := 45309670616624210399450310310121535555840
def mw188 : ℤ := 209973841104738309248932390279741581648000
def mw189 : ℤ := 7294632418573450495535764049327978472000
def mw190 : ℤ := 39156584753922561938771510271218157513600
def mw191 : ℤ := 30556835436481884463638762092153664000000
def mw192 : ℤ := 16111091483885073583453537313088019344000
def mw193 : ℤ := 833427500918231238117592689809460467712
def mw194 : ℤ := 30220163701656516578881662495509057126400
def mw195 : ℤ := 26599725247457480425597542401219764512000
def mw196 : ℤ := 29258169930431404373934114703237133280000
def mw197 : ℤ := 1818768309208932164846165485360062876000
def mw198 : ℤ := 2211379004881809804280227967755916857900
def mw199 : ℤ := 154706164866930673726707342695435404790400
def mw200 : ℤ := 33831509634091526415325382763029464992000
def mw201 : ℤ := 175192523169162804258195569328347673600000
def mw202 : ℤ := 162296992069943381858882938511827910822400
def mw203 : ℤ := 2084158654192225470117357391140656683200
def mw204 : ℤ := 245676956909314351087655647220915458560000
def mw205 : ℤ := 94264744373569506257629871277155457398400
def mw206 : ℤ := 2308871302576879889876246567978746252500
def mw207 : ℤ := 79899032002565074556956526394089709513600
def mw208 : ℤ := 7044878409880898463091916600346027235200
def mw209 : ℤ := 4605007374113052105859217963874595027200
def mw210 : ℤ := 12579230588018375770864623727936591680000
def mw211 : ℤ := 81742081195542081097272325160018730672000
def mw212 : ℤ := 22000921514266956813819908706350638080000
def mw213 : ℤ := 46446389863452464384730918380073569280000
def mw214 : ℤ := 227670795083343333511799433444482995478400
def mw215 : ℤ := 92936068577106611439118658339777689584000
def mw216 : ℤ := 41079118983467880502942115719516158873600
def mw217 : ℤ := 56595805489246463185079187308053028102400
def mw218 : ℤ := 3463376320055519267141016857135622781440
def mw219 : ℤ := 46489678713654147054387739959704120304000
def mw220 : ℤ := 22629883043667875602363139892747467664000
def mw221 : ℤ := 291715922300280390346204715439760312320000
def mw222 : ℤ := 52850046745324392181244802388256524790400
def mw223 : ℤ := 24968027499582806919488578406428139529600
def mw224 : ℤ := 3018875254457887921625709363433221316800
def mw225 : ℤ := 32882065104457982148062321226594690432000
def mw226 : ℤ := 39497256204605875826291736567616290192000
def mw227 : ℤ := 13111110504834638572309835930603141394000
def mw228 : ℤ := 1913934901539969837122095086288460848000
def mw229 : ℤ := 14020494659439104654732918673283172832000
def mw230 : ℤ := 177094686175083801566057082268584239184000
def mw231 : ℤ := 364825744978902120319287472339341902400
def mw232 : ℤ := 183598199317148362642734865467197610672000
def mw233 : ℤ := 211860725692941065614562083838932070400000
def mw234 : ℤ := 36481768563182262736888972160892878774400
def mw235 : ℤ := 1217167417755510918576885457378001712000
def mw236 : ℤ := 38297900413723961861093915155499258880000
def mw237 : ℤ := 3139351069248079320490506153039120480000
def mw238 : ℤ := 555736917653739638578535860163802816000
def mw239 : ℤ := 21445805670504202579397137861676513184000
def mw240 : ℤ := 7590280657988640976518522602761589462400
def mw241 : ℤ := 51521370948861497362733589450878756976000
def mw242 : ℤ := 65373256468375884497259421719024168086400
def mw243 : ℤ := 45224116445993189006185367896387422720000
def mw244 : ℤ := 4196472066610178799673056660655769856000
def mw245 : ℤ := 326275703178941401674580155365986106304000
def mw246 : ℤ := 6877928238457569536146705101905774551200
def mw247 : ℤ := 34896452613486379213132539522870400857600
def mw248 : ℤ := 738817670737360871237952616702002624000
def mw249 : ℤ := 3920595731584582918241902931201137248000
def mw250 : ℤ := 7170670715761082220800562837625393152000
def mw251 : ℤ := 256562282988536955272169883002614284790400
def mw252 : ℤ := 189859804178674108800742175132581432320000
def mw253 : ℤ := 12966283836880479640737381381103871424000
def mw254 : ℤ := 5176300595688827870357552637729284853120
def mw255 : ℤ := 50928059060803140772731270153589440000000
def mw256 : ℤ := 186607501062617761106746210319643830006400
def mw257 : ℤ := 191540430127680612446242307047649883840000
def mw258 : ℤ := 647513893773068504110440434809922880000
def mw259 : ℤ := 113050105503170811887308873486937838912000
def mw260 : ℤ := 90948392039180534230705917520551888000
def mw261 : ℤ := 5252623005704453457126602763126636576000
def mw262 : ℤ := 136894622755438842397101654172848414720000
def mw263 : ℤ := 3368490430283537989218927279585924916800
def mw264 : ℤ := 26375641787589946606197524812543970976000
def mw265 : ℤ := 55267676237807635522225047584306176857600
def mw266 : ℤ := 10185611812160628154546254030717888000000
def mw267 : ℤ := 2070314948293684169149723905901574928000
def mw268 : ℤ := 110534259385567136733135948741350520576000
def mw269 : ℤ := 40228073852128400896380430294320298656000
def mw270 : ℤ := 247048921555978928575823681737923777398400
def mw271 : ℤ := 275940956006196617491851204509685983280000
def mw272 : ℤ := 35153639311743435074034832437146027529600
def mw273 : ℤ := 1629697889945700504727400644914862080000
def mw274 : ℤ := 1033948140538916808946755968500302537600
def mw275 : ℤ := 6834667300804835415586791809434500411600
def mw276 : ℤ := 167044033719434301734558566103773363200000
def mw277 : ℤ := 79226235077938405943099400414431412336000
def mw278 : ℤ := 156386790815937177372207474610503856310400
def mw279 : ℤ := 160968316273480487040371725574450143008000
def mw280 : ℤ := 3138677417673200972067586427243438080000
def mw281 : ℤ := 296054992932260817940041419656846132608000
def mw282 : ℤ := 62857410350772209343086496973436849750400
def mw283 : ℤ := 99197673438632357597125968005161511232000
def mw284 : ℤ := 190267228651160533926924025293810147840000
def mw285 : ℤ := 27704317584052841424708737749921738790400
def mw286 : ℤ := 10756369845492057639349220908367758224000
def mw287 : ℤ := 1427358844823760905903384287029776496000
def mw288 : ℤ := 5092805906080314077273127015358944000000
def mw289 : ℤ := 814848944972850252363700322457431040000
def mw290 : ℤ := 7537352740998864834364227982731237120000
def mw291 : ℤ := 2648259071161763320182026047986650880000
def mw292 : ℤ := 20778648096807681435274358222664491520000
def mw293 : ℤ := 6601785433807814544613312797687520000000
def mw294 : ℤ := 3772448819318751168350464455821440000000
def mw295 : ℤ := 9106691449835465320398021196352956160000
def mw296 : ℤ := 324430598461412600478139943200643840000
def mw297 : ℤ := 10728844442142528322788720912356175360000
def mw298 : ℤ := 8352201685971715086727928305188668160000
def mw299 : ℤ := 1833410126188913067818325725529219840000
def mw300 : ℤ := 17519252316916280425819556932834767360000
def mw301 : ℤ := 1782482067128109927045594455375630400000
def mw302 : ℤ := 4023316665803448121045770342133565760000
def mw303 : ℤ := 10949532698072675266137223083021729600000
def mw304 : ℤ := 6437306665285516993673232547413705216000
def mw305 : ℤ := 7415125399252937296509672934362622464000
def mw306 : ℤ := 3707562699626468648254836467181311232000
def mw307 : ℤ := 11611597465863116096182729595018392320000
def mw308 : ℤ := 6926216032269227145091452740888163840000
def mw309 : ℤ := 594490961799258452599975916189760000000
def mw310 : ℤ := 2576127501130119961266562303488960000000
def mw311 : ℤ := -2107921680635006777645683746889412090400
def mw312 : ℤ := 7555177561670145933634683927284993424000
def mw313 : ℤ := 1124224896338670281411031331674353114880
def mw314 : ℤ := 10915786855230613659801782888061909709440
def mw315 : ℤ := 6993065113500810792929168261447816866560
def mw316 : ℤ := 6146766746397817466095968888803650045200
def mw317 : ℤ := 2634556800962423114718836995138823347200
def mw318 : ℤ := 8030521294710532668503983371319353657600
def mw319 : ℤ := 11414736364719573635823399040827948326400
def mw320 : ℤ := 768202845349340925798215631318787704000
def mw321 : ℤ := 923904689655179557861492203435509630400
def mw322 : ℤ := 3910697632900536683292402828635739801600
def mw323 : ℤ := 7575476622423324123937106595451438051200
def mw324 : ℤ := 9594557675570739457555891937356285900800
def mw325 : ℤ := 1378949361942388102428368979303425236800
def mw326 : ℤ := 8954425984365712226365475574754863288000
def mw327 : ℤ := 15110355123340291867269367854569986848000
def mw328 : ℤ := 3077964569487289820451946139907561780000
def mw329 : ℤ := 3313575160771512740982962416071777511200
def mw330 : ℤ := 2451105375207356624975979530943291955200
def mw331 : ℤ := 7227921307032116775878981965463903817600
def mw332 : ℤ := 11506462077597106880694827772925714022400
def mw333 : ℤ := 825531415897799203842858588879891264000
def mw334 : ℤ := 1313738969384695848565064314851013838400
def mw335 : ℤ := 9211188282130594727761329061779210048000
def mw336 : ℤ := 2284972249861367582669876320891046208000
def mw337 : ℤ := -3463108016134613572545726370444081920000
def mw338 : ℤ := 2949583420604848569754019396395388400000
def mw339 : ℤ := 2998179745329290611129645190446448582400
def mw340 : ℤ := 1854377700185867040079290295579109818800
def mw341 : ℤ := 8593062382068639047734898963252840108400
def mw342 : ℤ := 14647490251100481183198478291418445000000
def mw343 : ℤ := -1608730315948746532466436074864972101200
def mw344 : ℤ := 477079820357025849648299002289908641600
def mw345 : ℤ := 83376271519965909358726426083642263040
def mw346 : ℤ := 2775461007749853616856206948755755782560
def mw347 : ℤ := 6783972100090731016700747008302719500320
def mw348 : ℤ := -4382595904309945374008820345946108706880
def mw349 : ℤ := -5948042665110054176482070530094640499680
def mw350 : ℤ := 2549163443816795693813599070644181625600
def mw351 : ℤ := 2303394001698361957395336415381376775600
def mw352 : ℤ := 8200173118245205995083358608425856521200
def mw353 : ℤ := 18127366587822316792397835719886013915200
def mw354 : ℤ := -794888269457349494831102482723363242000
def mw355 : ℤ := 3172581657360200559625863581338884717120
def mw356 : ℤ := 2191297952154972687004410172973054353440
def mw357 : ℤ := 4220199493402818601278076762098845798400
def mw358 : ℤ := 2437327151455470104137182226021959724800
def mw359 : ℤ := 2558925205107337914748750850631516849600
def mw360 : ℤ := 162380514086803099009750217794879797504
def mw361 : ℤ := 6366007382600392596591408769198680000000
def mw362 : ℤ := 1831452998143639862242679008718146778496
def mw363 : ℤ := 3183003691300196298295704384599340000000
def mw364 : ℤ := 2267277192228376367174364880240266610752
def mw365 : ℤ := 579930407452868210749107920695999276800
def mw366 : ℤ := 6076042178873958491216854808850680361600
def mw367 : ℤ := 2283798715956877066626983186861026214400
def mw368 : ℤ := 2041104333321757764982212791168826892800
def mw369 : ℤ := 4870153400457610629047992022371368391680
def mw370 : ℤ := 2518571389837319107608421633556025048960
def mw371 : ℤ := 2518303085916413413013131146864484187520
def mw372 : ℤ := 4966758959904826303860617121728810136000
def mw373 : ℤ := 210078243625812955687516489383556440000
def mw374 : ℤ := 12521936521574972237495301049013803560000
def mw375 : ℤ := 7946814335847722086176987394766096217600
def mw376 : ℤ := 7163540787492569781092380459803890630400
def mw377 : ℤ := 3581770393746284890546190229901945315200
def mw378 : ℤ := 35060366434795247077922042410906197504
def mw379 : ℤ := 8324780528396040310765915953300800378496
def mw380 : ℤ := -12732014765200785193182817538397360000000
def mw381 : ℤ := 1591501845650098149147852192299670000000
def mw382 : ℤ := 612115272752274292060598600248609810752
def mw383 : ℤ := 125215594409983025278293008610379276800
def mw384 : ℤ := 8391144793433331314163411247864301395200
def mw385 : ℤ := 1607153794951346027307638818375967409600
def mw386 : ℤ := 563281190932380912202064326890561892800
def mw387 : ℤ := 5202369551189049224391633397893025867200
def mw388 : ℤ := 7736935612209388191574510416608598809400
def mw389 : ℤ := -10240393634714995728105507221984928933600
def mw390 : ℤ := 34238639096479733474533244541900583500
def mw391 : ℤ := 1217490372156324034790965158146264478600
def mw392 : ℤ := 94617585851075583326799090858157003200
def mw393 : ℤ := 6776292823572751568295112693672279430400
def mw394 : ℤ := -6776292823572751568295112693672279430400
def mw395 : ℤ := 2772718250327837326592000460125740569600
def mw396 : ℤ := 1488930485407008406221926211181270142400
def mw397 : ℤ := 329491828375510266643912128164876152320
def mw398 : ℤ := 7012280214166022434945482190871447485440
def mw399 : ℤ := -7012280214166022434945482190871447485440
def mw400 : ℤ := 2454357902640688893280652930885353476480
def mw401 : ℤ := 1429933637758690689559333836881478128640
def mw402 : ℤ := 5308336028332143723292416331453928729600
def mw403 : ℤ := 6902449604707519012730844814816488768000
def mw404 : ℤ := -6902449604707519012730844814816488768000
def mw405 : ℤ := 3256220942171630436062998051389526140800
def mw406 : ℤ := 847731817144755991206263468487222899200
def mw407 : ℤ := 1224230545504548584121197200497219621504
def mw408 : ℤ := 2203617118402372441208450792548279810752
def mw409 : ℤ := 1126562381864761824404128653781123785600
def mw410 : ℤ := 2170434985883726939509703145266529302400
def mw411 : ℤ := 2434980744312648069581930316292528957200
def mw412 : ℤ := 1251729011252803768265498402688165062100
def mw413 : ℤ := 849909311407645499441622364868337237504
def mw414 : ℤ := 6873330845163150798743074753923501338496
def mw415 : ℤ := -10185611812160628154546254030717888000000
def mw416 : ℤ := 1656140483498738677901589638397193330752
def mw417 : ℤ := 6666712038316694631794649913263272217600
def mw418 : ℤ := 3934765330590951386303807244760820544000
def mw419 : ℤ := 8510193222688986575445458567744002684800
def mw420 : ℤ := -9398658746042437877285492581765723891200
def mw421 : ℤ := 444232761676725650920017007010860603200
def mw422 : ℤ := 876509160869881176948051060272654937600
def mw423 : ℤ := 7723240156570796298184697118791838576000
def mw424 : ℤ := -13691648455640152862338458271808507750400
def mw425 : ℤ := 792931247359975339706752925826697243200
def mw426 : ℤ := -1047616219914858703288711082547611596800
def mw427 : ℤ := 826401620557636333826911925905509343200
def mw428 : ℤ := 4350435582973002925721221685206857232800
def mw429 : ℤ := 4241221842880592297427890657367201974400
def mw430 : ℤ := 4140357339347189970033705195823300792800
def mw431 : ℤ := 710649381973293686923360143347235294000
def mw432 : ℤ := 4611170423420562625312050447939131101200
def mw433 : ℤ := 4082208666643515529964425582337653785600
def mw434 : ℤ := 3893653073273489985219064527946575294000
def mw435 : ℤ := 5527461412608572898299744738273499801600
def mw436 : ℤ := 1183012034274318456297863199342509330400
def mw437 : ℤ := 3993825169256320803250270411769857245600
def mw438 : ℤ := 4954442670313956542369793204241201948800
def mw439 : ℤ := 3783746925630507847562753922386300805600
def mw440 : ℤ := -17530383617239781496035281383784434827520
def mw441 : ℤ := -1565446760800108802473250184148531792800
def mw442 : ℤ := 4893535226115503520697607955465323750400
def mw443 : ℤ := 2470674600588365629552203539421616934400
def mw444 : ℤ := 7698331321575194978612757236305136044800
def mw445 : ℤ := -19968674874531685394467308658457545612800
def mw446 : ℤ := 41514724992668865953233137477837552000
def mw447 : ℤ := 2546402953040157038636563507679472000000
def mw448 : ℤ := 4074244724864251261818501612287155200000
def mw449 : ℤ := 4879326644811742007732637033619240320000
def mw450 : ℤ := 7749925064229367806877258366509301536000
def mw451 : ℤ := 10292351442794914189316499021587739840000
def mw452 : ℤ := 66712269146428771731403119293657400000
def mw453 : ℤ := 1204500920136344419488217208245561752000
def mw454 : ℤ := 1685338694770339160019399584843858304000
def mw455 : ℤ := 13816782423195892091641993592668815072000
def mw456 : ℤ := 8481878206505640695919390315460345152000
def mw457 : ℤ := 388915543559103387706984393643045328000
def mw458 : ℤ := 1611531015146399085854739788845148832000
def mw459 : ℤ := 1851577000988214486690986581598933088000
def mw460 : ℤ := 1831182023605002930409518732460000302000
def mw461 : ℤ := 1540573786589295008375120922146080560000
def mw462 : ℤ := 8184139091071064722177915113681823008000
def mw463 : ℤ := 4854882454590149786029527493725381120000
def mw464 : ℤ := 7678629509416390493576522208485545536000
def mw465 : ℤ := 10304573537905710300168053791534669440000
def mw466 : ℤ := 74351078590676341013624850510488400000
def mw467 : ℤ := 1238620935653983562282140941014073552000
def mw468 : ℤ := 2548907611682491619330304389818173120000
def mw469 : ℤ := 3179872867997278072428528281925963600000
def mw470 : ℤ := 5815316435772429454727580149636260416000
def mw471 : ℤ := 8913662664961716925574842717947502560000
def mw472 : ℤ := 1549173114594643735423631284155621072000
def mw473 : ℤ := 1549750446287986895061528160447340544000
def mw474 : ℤ := 2125958193756111486842062238703942576000
def mw475 : ℤ := 8502535550878557565480641648877895856000
def mw476 : ℤ := 16458026874902110828283624578917330048000
def mw477 : ℤ := -1337149822378502085703664131740139344000
def mw478 : ℤ := 114972495596699920631269744790131632000
def mw479 : ℤ := 2353930012589673444543758431512802944000
def mw480 : ℤ := 2633551398932996895907142448416433240000
def mw481 : ℤ := 7209700926541301179547940509320687128000
def mw482 : ℤ := -4666415121943658815906949346624753792000
def mw483 : ℤ := -5522313838659484013634877029076672872000
def mw484 : ℤ := 1453654032057909349459272851369021568000
def mw485 : ℤ := 2234924663463431560873191026676679272000
def mw486 : ℤ := 8405581132949997184649794774539949032000
def mw487 : ℤ := 17305734529003152034132091055429643872000
def mw488 : ℤ := -1137234960632001477441829426246850760000
def mw489 : ℤ := 3857508263680898879120123944551551616000
def mw490 : ℤ := 2700815158340083938405688891530396048000
def mw491 : ℤ := 2427181201665030997614497517877298688000
def mw492 : ℤ := 3088114531658107886407951482049172155392
def mw493 : ℤ := 2295816531237381264778416566015750519424
def mw494 : ℤ := 2629680515216382334428133680634621452288
def mw495 : ℤ := -2588418601765319629774066805556183288000
def mw496 : ℤ := 2876954883548011386293536279997109120000
def mw497 : ℤ := 8523723545261401136311560979196511840000
def mw498 : ℤ := 914975430899938691392353121514110656000
def mw499 : ℤ := 2823384330856694875009012349599701360000
def mw500 : ℤ := 2365896615406725529312835788842646032000
def mw501 : ℤ := 1019251731169429637702391250802684928000
def mw502 : ℤ := 3055597224904017593582905478249004384000
def mw503 : ℤ := 4838208770148383799799956030074177808000
def mw504 : ℤ := 3386757332469474554997013799579676288000
def mw505 : ℤ := 2333146881338802098352049355707063536000
def mw506 : ℤ := 2611015340165671917641317285788964944000
def mw507 : ℤ := 2588418601765319629774066805556183288000
def mw508 : ℤ := -1145881328868070667386453578455762400000
def mw509 : ℤ := 523831464625403733662378778722634240000
def mw510 : ℤ := 4639364294513948970321630385027163736000
def mw511 : ℤ := 668430775173041222642097920765861400000
def mw512 : ℤ := 11932626123871393037125124922950840040000
def mw513 : ℤ := 5665746570514349410966353804586825200000
def mw514 : ℤ := 2345824751200686207285498812920719744000
def mw515 : ℤ := 8066612800930749781933150644096616608000
def mw516 : ℤ := -11559102389600442089540068131937000128000
def mw517 : ℤ := 858431610899883709371133813261945080000
def mw518 : ℤ := 887813183434962444432324930658246680000
def mw519 : ℤ := 2971822006394732607891445384362455788800
def mw520 : ℤ := 10518426678122976679496052881171594990400
def mw521 : ℤ := 2198903830048610274763960474331480054400
def mw522 : ℤ := -9125119862317837419855413215219643894400
def mw523 : ℤ := 1966799200878999960692237710606496181600
def mw524 : ℤ := 1496308815255613611853488659837585738400
def mw525 : ℤ := 1895180933307822683723315911263896064000
def mw526 : ℤ := 2883459085856547717621682827889518240000
def mw527 : ℤ := 1220493673459838709647578691987230800000
def mw528 : ℤ := 2762402594009150676961544386807076736000
def mw529 : ℤ := -6926216032269227145091452740888163840000
def mw530 : ℤ := 3568521014571577533764205062952463872000
def mw531 : ℤ := 523548530963954827324752493888447632000
def mw532 : ℤ := 1227201939303869230878395445313913280000
def mw533 : ℤ := 4525574112782933289198778973349892584000
def mw534 : ℤ := 441184847121893014661838148378917552000
def mw535 : ℤ := -3029603448887212644435904953935100840000
def mw536 : ℤ := 3986656547098568399870478864332529552000
def mw537 : ℤ := -523548530963954827324752493888447632000
def mw538 : ℤ := 437631801635234832228421159702168080000
def mw539 : ℤ := 7285608354935561465956275959089670496000
def mw540 : ℤ := 1450001728612533344294989035814108752000
def mw541 : ℤ := 5836779968860213292061442986852629736000
def mw542 : ℤ := 1859935156949748036970789928734214340000
def mw543 : ℤ := 8095227187960745905578855104538681444000
def mw544 : ℤ := -9813624780770678547152096044971045132000
def mw545 : ℤ := 859198796404966320786620470216181844000
def mw546 : ℤ := 3799947985712206275551334946723085760000
def mw547 : ℤ := 1616072400460134752152240085794822800000
def mw548 : ℤ := 6753596716294715446893353067314944896000
def mw549 : ℤ := -9539182851976574253685357996399958880000
def mw550 : ℤ := 1392793067840929403396002464542506992000
def mw551 : ℤ := 891877634302315002782456368564735068000
def mw552 : ℤ := 4284959569228324256765677242547631508000
def mw553 : ℤ := 4372173870369949635338979542685653424000
def mw554 : ℤ := 4074881325602511301078160753164075068000
def mw555 : ℤ := 4565961150221391507610021954510236864000
def mw556 : ℤ := 1243105800673517293215970873327713264000
def mw557 : ℤ := 3933731402857121966332162737784653312000
def mw558 : ℤ := 5074630203112354216206008552211609816000
def mw559 : ℤ := 3723653159231309010644646248401096872000
def mw560 : ℤ := -18665660487774635263627797386499015168000
def mw561 : ℤ := -855898716715825197727927682451919080000
def mw562 : ℤ := 3794219562815938862916831022199128704000
def mw563 : ℤ := 2516479419892514156959735911641041728000
def mw564 : ℤ := 7560916863662749396390160119646861664000
def mw565 : ℤ := -19602236320098497175207049680702147264000
def mw566 : ℤ := 270538821513411502990894998574961520000
def mw567 : ℤ := 3798596605197654262386093612580852356000
def mw568 : ℤ := 5859722560172408432438962612965937920000
def mw569 : ℤ := 958645817615117943957294497008742400000
def mw570 : ℤ := 2875937452845353831871883491026227200000
def mw571 : ℤ := 9802153485114580976963336231914391040000
def mw572 : ℤ := 1787574873034190241122867582390989344000
def mw573 : ℤ := 4131538791307654795187824291209943320000
def mw574 : ℤ := 5244316881786203421072002544065872584000
def mw575 : ℤ := 8532996295637566236471124314233910672000
def mw576 : ℤ := 1644339706925681407699560885084019044000
def mw577 : ℤ := 965405019571349537273087139848979822000
def mw578 : ℤ := 292199738861358020183545662506219412000
def mw579 : ℤ := 2212187565453636427315514547296541300000
def mw580 : ℤ := 8473792426979382585322824212680362948000
def mw581 : ℤ := 17032889352885610431439973302867988208000
def mw582 : ℤ := -1250920450680977145230211823147540620000
def mw583 : ℤ := 2462371655589831856361556911926049424000
def mw584 : ℤ := -5008774608629988894998120419605521424000
def mw585 : ℤ := 3800218910304833072112321745783325568000
def mw586 : ℤ := 2707976327512092164281664166376424304000
def mw587 : ℤ := 2423600617079026884676509880454284560000
def mw588 : ℤ := 3142018729484597580245268267190022784000
def mw589 : ℤ := 2302554555965692476508081164158356848000
def mw590 : ℤ := 2626311502852226728563301381563318288000
def mw591 : ℤ := 3637718504343081483766519296684960000000
def mw592 : ℤ := 9094296260857703709416298241712400000000
def mw593 : ℤ := 2728288878257311112824889472513720000000
def mw594 : ℤ := 3509670812990205015537937817441649408000
def mw595 : ℤ := 4050963326436455540322395888788371456000
def mw596 : ℤ := -10977179358705682685413848629676535296000
def mw597 : ℤ := 494729716590659081792246624349154560000
def mw598 : ℤ := 2968378299543954490753479746094927360000
def mw599 : ℤ := 2854199409988886020681758121670228178000
def mw600 : ℤ := 2798258120114285070739211117110894777500
def mw601 : ℤ := 6044285284502225255741170448525301709500
def mw602 : ℤ := -9066308564114914126250569583873530089000
def mw603 : ℤ := 1511011639806344435254699567674114189750
def mw604 : ℤ := 2922893345208168405237939860370451712000
def mw605 : ℤ := 3554401277562127350819807610274960768000
def mw606 : ℤ := 549551481754259076449453909601788272000
def mw607 : ℤ := 119557725746772534507597360820241016000
def mw608 : ℤ := -2707976327512092164281664166376424304000
def mw609 : ℤ := 7443414344559367791110776007080749098250
def mw610 : ℤ := 3022023279612688870509399135348228379500
def mw611 : ℤ := 811447109777773167569896788396390495375
def mw612 : ℤ := 98494866223593274254462276477041976960
def mw613 : ℤ := 7624745290347203023930234842314796599040
def mw614 : ℤ := 1280433260906712565308009594201545700480
def mw615 : ℤ := 5246704134554678568295724322354322089000
def mw616 : ℤ := 384745571185911227556493267488445222500
def mw617 : ℤ := 7800189270807978543695995772289527620500
def mw618 : ℤ := -10108662697923445909034955377220198955500
def mw619 : ℤ := 1154236713557733682669479802465335667500
def mw620 : ℤ := 1332102201969566913676267978785226644000
def mw621 : ℤ := 3844735001561072345871865632327139932000
def mw622 : ℤ := 3634656757935259390184349142943583492000
def mw623 : ℤ := -20035098434519955579992481678422085696000
def mw624 : ℤ := 2533071000406438938957838044288480000000
def mw625 : ℤ := 2569027276659576653791360619053985424000
def mw626 : ℤ := 7403273293361561905895285997408030576000
def mw627 : ℤ := -19181853465961997200554052021398597696000
def mw628 : ℤ := 533278105348723987149018535639680000000
def mw629 : ℤ := 1273201476520078519318281753839736000000
def mw630 : ℤ := 720632035710364441934147472673290576000
def mw631 : ℤ := 1513109899129920436607191937192522937600
def mw632 : ℤ := 5805798732931558048091364797509196160000
def mw633 : ℤ := 10822212550420667414205394907637756000000
def mw634 : ℤ := 84031297450325182275006595753422576000
def mw635 : ℤ := -17824820671281099270455944553756304000000
def mw636 : ℤ := 628961529400918788543231186396829584000
def mw637 : ℤ := -25464029530401570386365635076794720000000
def mw638 : ℤ := -50928059060803140772731270153589440000000
def mw639 : ℤ := 29985656137602683736131284886854509381120
def mw640 : ℤ := 1100046075713347840690995435317531904000
def mw641 : ℤ := 28373139635777203451968967630446097280
def mw642 : ℤ := 12732014765200785193182817538397360000000
def mw643 : ℤ := 3828452100837747968004345185571314640000
def mw644 : ℤ := 4137300567481059218317620583214607888000
def mw645 : ℤ := 1721195758766804452556375469258599040000
def mw646 : ℤ := 2967854221454345741726157450942015120000
def mw647 : ℤ := 2293661670107900095954263238171489152000
def mw648 : ℤ := 5016413817489109366114030110128559840000
def mw649 : ℤ := 7010247329719552327366459336641586416000
def mw650 : ℤ := -21899065396145350532274446166043459200000
def mw651 : ℤ := -13852432064538454290182905481776327680000
def mw652 : ℤ := 8046633331606896242091540684267131520000
def mw653 : ℤ := 3452749766834111238829238654480640000000
def mw654 : ℤ := 58696746036179891060097057126170880000
def mw655 : ℤ := 6495485498856671768047505218741704000
def mw656 : ℤ := 102568247761015816988471070779665512000
def mw657 : ℤ := 768461883456001071670865872336676534400
def mw658 : ℤ := 495392536271508299069958460250438918400
def mw659 : ℤ := 175486006899343703713496054613978528000
def mw660 : ℤ := 44134054571688936470493320342845764000
def mw661 : ℤ := 1514107828025944441928658436657293561600
def mw662 : ℤ := 837541511214800344680069122311812153600
def mw663 : ℤ := 593872959895467133078629048570670080000
def mw664 : ℤ := 336868162601737166817211040526596534400
def mw665 : ℤ := 57272486757360820174079996181197616000
def mw666 : ℤ := 150117559588097175187034594802374918400
def mw667 : ℤ := 322755047929802737128496527526406918400
def mw668 : ℤ := 668030024613213861011420392974470918400
def mw669 : ℤ := 6527855027920741560911529331127460000
def mw670 : ℤ := 350972013798687407426992109227957056000
def mw671 : ℤ := 44943405192488820423319145458435447875
def mw672 : ℤ := 38188029986184216240046942471811151360
def mw673 : ℤ := 516618497925507050119791712115047710720
def mw674 : ℤ := 864534645718160216891289437897600342400
def mw675 : ℤ := 3652534500217550000385995476125526032000
def mw676 : ℤ := 80621707055576497426662722582122944000
def mw677 : ℤ := 489686235681247826446956772171716768000
def mw678 : ℤ := 236896398455394779075360466495155286000
def mw679 : ℤ := 592837134965416899706980276974325888000
def mw680 : ℤ := 1214150192032231028055368328549287961600
def mw681 : ℤ := 7133723606291158137851518910684976000
def mw682 : ℤ := 2182137852639158302940078829631764480000
def mw683 : ℤ := 1426417247423342205541329219132314400000
def mw684 : ℤ := 790981812209609458425293210258333616000
def mw685 : ℤ := 14182991750548929559024152353911248000
def mw686 : ℤ := 3140319072307709598105677921733323088000
def mw687 : ℤ := 174486230741446018458400598514837292800
def mw688 : ℤ := 1726374883417055619414619327240320000000
def mw689 : ℤ := 2969019524500652254269262318987902336000
def mw690 : ℤ := 2458357833985887202046417921990215680000
def mw691 : ℤ := 147236155694265162184786745651585105280
def mw692 : ℤ := 475271005404715412024844700789260096000
def mw693 : ℤ := 559647577831724005423734220408130736000
def mw694 : ℤ := 72408732426379181354888761517972304000
def mw695 : ℤ := 132412953558088166009101302399332544000
def mw696 : ℤ := 20753059852499082784056839584489761216
def mw697 : ℤ := 5189180783947071207226948139302134864000
def mw698 : ℤ := 21909712377133671746373275003009366400
def mw699 : ℤ := 491033439690880233630936546449157110400
def mw700 : ℤ := 523618765615377158447387486250818150400
def mw701 : ℤ := 45806480239999209101801232816109824000
def mw702 : ℤ := 1703836427713478854502325100721004729600
def mw703 : ℤ := 176090238108539673180291171378512640000
def mw704 : ℤ := 432974820760997549349186527271872256000
def mw705 : ℤ := 4633590187091377282508838274313018880000
def mw706 : ℤ := 696419627970440236871857436608745088000
def mw707 : ℤ := 941099371797706633612327805060708534400
def mw708 : ℤ := 38963358628327226292834072541364352000
def mw709 : ℤ := 691897157376454654949827505173568342400
def mw710 : ℤ := 1532546143381405699744842942274413072000
def mw711 : ℤ := 513769165304915752337790711786719232000
def mw712 : ℤ := 16961633229572571460748634890136144000
def mw713 : ℤ := 50422041739791812335991875330050158400
def mw714 : ℤ := 29099376640674024046479112313964240000
def mw715 : ℤ := 2128361275020717020395313437588228512000
def mw716 : ℤ := 836308416374291357513860411897221110400
def mw717 : ℤ := 117684817833936410255970331263813564000
def mw718 : ℤ := 1035824930050233371648771596344192000000
def mw719 : ℤ := 13519673305759816819540737606450756000
def mw720 : ℤ := 82277328870001050766593136199230464000
def mw721 : ℤ := 646182118863003918346892014186051776000
def mw722 : ℤ := 122619299189394095908773836870216517600
def mw723 : ℤ := 216170908318538981144367250092608736000
def mw724 : ℤ := 4505665808230173461110214982164511168000
def mw725 : ℤ := 538197369905267089352507575267169760000
def mw726 : ℤ := 282693887159542857679143914835602400000
def mw727 : ℤ := 33086379259801171818491979707965554750
def mw728 : ℤ := 3240482711443000061343277763897613561600
def mw729 : ℤ := 300561867202909383340085224872539712000
def mw730 : ℤ := 186750603013639991630176445724221616000
def mw731 : ℤ := 1008945904715996919455322344621253110400
def mw732 : ℤ := 241251626482549333734259606683005625600
def mw733 : ℤ := 690549953366822247765847730896128000000
def mw734 : ℤ := 138109990673364449553169546179225600000
def mw735 : ℤ := 3069192427110926906585795605451021904000
def mw736 : ℤ := 28567039557922743633330705160670640000
def mw737 : ℤ := 1809240877821074289146521054947855360000
def mw738 : ℤ := 3675054428971158387140422814047183113600
def mw739 : ℤ := 30401145896690797557473260751605588800
def mw740 : ℤ := 17618769475518418438461296440505040000
def mw741 : ℤ := 3079852792016027225035680879796730880000
def mw742 : ℤ := 276219981346728899106339092358451200000
def mw743 : ℤ := 546138694368985545201814824172475232000
def mw744 : ℤ := 17558081601179365676800489026555648000
def mw745 : ℤ := 1320288351465278711337815495990215728000
def mw746 : ℤ := 54070061348622182000065877329166822400
def mw747 : ℤ := 340915880102783058443901951646782192000
def mw748 : ℤ := 1353477908598971605621061552556410880000
def mw749 : ℤ := 249590648770020816176868589235769264000
def mw750 : ℤ := 10672696154267583132881093055189264000
def mw751 : ℤ := 3694442250512499025547285360294284800000
def mw752 : ℤ := 318395951349174671689474613725125110400
def mw753 : ℤ := 618344323867903896483831277534301616000
def mw754 : ℤ := 2022232379062653526191799714446129840000
def mw755 : ℤ := 22519928753608386754427337921657081600
def mw756 : ℤ := 2628103644397869195825360367341120144000
def mw757 : ℤ := 32576062449512735737517495502831945600
def mw758 : ℤ := 751404668007273458350213062181349280000
def mw759 : ℤ := 764102786875373006231843958535394726400
def mw760 : ℤ := 373501206027279983260352891448443232000
def mw761 : ℤ := 763748248423705406029027590371117568000
def mw762 : ℤ := 511006965491448463346727320863134720000
def mw763 : ℤ := 422670520675601998620805518162406596000
def mw764 : ℤ := 37150759777149836971628915981438352000
def mw765 : ℤ := 3993450380320333058829897427772308224000
def mw766 : ℤ := 250549418430884385846480074164580534400
def mw767 : ℤ := 1383775787802940931741788121749478496000
def mw768 : ℤ := 557109648852959157712985637196539242400
def mw769 : ℤ := 71465322052875091604361282322174161216
def mw770 : ℤ := 1832503779375119113618133050382418672000
def mw771 : ℤ := 2299651559352790175152795596034820169600
def mw772 : ℤ := 1001901663591088228727274326563919712000
def mw773 : ℤ := 1024421592344696615481701664485576793600
def mw774 : ℤ := 1160123921656261376246624187905495040000
def mw775 : ℤ := 661292136080040809680713923447448565200
def mw776 : ℤ := 1085501367320559147097427267485532208000
def mw777 : ℤ := 1181583393057702481396784277345285110400
def mw778 : ℤ := 65596079945264481196257625080392016000
def mw779 : ℤ := 1022013930982896926693454641726269440000
def mw780 : ℤ := 63798815417244394216303628440358918400
def mw781 : ℤ := 4699485284790839191701057922831589001600
def mw782 : ℤ := 867278318581659127724485940223526665600
def mw783 : ℤ := 345274976683411123882923865448064000000
def mw784 : ℤ := 387916436303812397682464962830899904000
def mw785 : ℤ := 16221325783529311783093463850483921216
def mw786 : ℤ := 21556102779315947212564681313068263840
def mw787 : ℤ := 406077268476792718997870386951275177600
def mw788 : ℤ := 507554215724614352107898082208654080000
def mw789 : ℤ := 150280933601454691670042612436269856000
def mw790 : ℤ := 53987111140809216156889126107833568000
def mw791 : ℤ := 1277646891844877437538274398607379824000
def mw792 : ℤ := 688478303506721781022550187703439616000
def mw793 : ℤ := 979372471362495652893913544343433536000
def mw794 : ℤ := 901685601608728150020255674617619136000
def mw795 : ℤ := 302115604597984733397558382267056000000
def mw796 : ℤ := 87354569100903014342379737958360192000
def mw797 : ℤ := 3491291086106397005532670030961280144000
def mw798 : ℤ := 2511918614743901352638756486617846608000
def mw799 : ℤ := 66450775111603100309184795444087072000
def mw800 : ℤ := 840667512954919422952882325698502918400
def mw801 : ℤ := 601123734405818766680170449745079424000
def mw802 : ℤ := 89141712380216350319597751885919371264
def mw803 : ℤ := 3481234952410492656549579873380105280000
def mw804 : ℤ := 2132452151893848338412489714191595177600
def mw805 : ℤ := 74281286513727887695064751626205232320
def mw806 : ℤ := 1109377763558784130114767823983458726400
def mw807 : ℤ := 197096904536747945114176139779514647200
def mw808 : ℤ := 82155953121322945243271521371331680000
def mw809 : ℤ := 26702957387912633830886714829284832000
def mw810 : ℤ := 701091629998687643641898250163089204000
def mw811 : ℤ := 1001892400116104039648340882265090617600
def mw812 : ℤ := 1013305001296624984894344258422534918400
def mw813 : ℤ := 445706835526198334542369344810269616000
def mw814 : ℤ := 50366987223692597696421518872236336000
def mw815 : ℤ := 1491587899272336055174231098735636480000
def mw816 : ℤ := 15325132390292807759270771522246865600
def mw817 : ℤ := 2618047510701964846842270209759945280000
def mw818 : ℤ := 830602115784030884890858723818498960000
def mw819 : ℤ := 125146251184228815525356968725177828000
def mw820 : ℤ := 35325082864479792084461940673991427840
def mw821 : ℤ := 30016957307289713370949466706606518400
def mw822 : ℤ := 5285253546209230352447371704863058672000
def mw823 : ℤ := 1277517413728621158366818302157836800000
def mw824 : ℤ := 4454651430425199467556512981044559712000
def mw825 : ℤ := 65483557296613190963920779356384388000
def mw826 : ℤ := 936731011742094379094372446960597632000
def mw827 : ℤ := 1555066072135014086499270280196070153600
def mw828 : ℤ := 5040410428368606439223893318777200288000
def mw829 : ℤ := 1864484874090420068967788873419545600000
def mw830 : ℤ := 1809965323671542348705838823863103401600
def mw831 : ℤ := 87743003449671851856748027306989264000
def mw832 : ℤ := 4164749928127390402666313030517728976000
def mw833 : ℤ := 581711280442361080040689426612454918400
def mw834 : ℤ := 1298233912329625825799793734084720640000
def mw835 : ℤ := 1185942489638330546835806191146566918400
def mw836 : ℤ := 1671130887147709839593351508768629760000
def mw837 : ℤ := 4795567310527982526000414932691341904000
def mw838 : ℤ := 5103164155380816410989614731322385920000
def mw839 : ℤ := 767960518925834074566954412035958229760
def mw840 : ℤ := 3558878662792174733032752377622738672000
def mw841 : ℤ := 123637837602939838907385831344542008000
def mw842 : ℤ := 663670928032585795572398479173189110400
def mw843 : ℤ := 517912465025116685824385798172096000000
def mw844 : ℤ := 273069347184492772600907412086237616000
def mw845 : ℤ := 14125889846071715900298181183211194368
def mw846 : ℤ := 512206164434856213201384110093373849600
def mw847 : ℤ := 450842800804364075010127837308809568000
def mw848 : ℤ := 495901185261549226676849401749781920000
def mw849 : ℤ := 30826581512015799404172296362034964000
def mw850 : ℤ := 37481000082742539055597084199252828100
def mw851 : ℤ := 2622138387575096164859446486363311945600
def mw852 : ℤ := 573415417526975023988565809542872288000
def mw853 : ℤ := 2969364799477335665393145242853350400000
def mw854 : ℤ := 2750796475761752234896320991725896793600
def mw855 : ℤ := 35324722952410601188429786290519604800
def mw856 : ℤ := 4164016218801938154028061817303651840000
def mw857 : ℤ := 1597707531755415360298811377578906057600
def mw858 : ℤ := 39133411908082709997902484203029597500
def mw859 : ℤ := 1354220881399408043338246210069317110400
def mw860 : ℤ := 119404718811540651916812145768576732800
def mw861 : ℤ := 78050972442594103489139287523298220800
def mw862 : ℤ := 213207298102006368997705486914179520000
def mw863 : ℤ := 1385459003314272560970717375593537808000
def mw864 : ℤ := 372896974818084013793557774683909120000
def mw865 : ℤ := 787226946838177362453066413221585920000
def mw866 : ℤ := 3858827035310903957827109041431915177600
def mw867 : ℤ := 1575187603001806973544384039657248976000
def mw868 : ℤ := 696256253957082720388849418974850150400
def mw869 : ℤ := 959250940495702765848799784882254713600
def mw870 : ℤ := 58701293560263038426118929781959708160
def mw871 : ℤ := 787960656163629611091317626435663056000
def mw872 : ℤ := 383557339723184332243443049029618096000
def mw873 : ℤ := 4944337666106447294003469753216276480000
def mw874 : ℤ := 895763504158040545444827159122991945600
def mw875 : ℤ := 423186906772589947787942006888612534400
def mw876 : ℤ := 51167377194201490197045921414122395200
def mw877 : ℤ := 557323137363694612679022393671096448000
def mw878 : ℤ := 669445020417048742818504009620615088000
def mw879 : ℤ := 222222211946349806310336202213612566000
def mw880 : ℤ := 32439574602372370120713476038787472000
def mw881 : ℤ := 237635502702357706012422350394630048000
def mw882 : ℤ := 3001604850425149179085713258789563376000
def mw883 : ℤ := 6183487203032239327445550378632913600
def mw884 : ℤ := 3111833886731328180385336702833857808000
def mw885 : ℤ := 3590859757507475688382408200659865600000
def mw886 : ℤ := 618335060392919707404897833235472521600
def mw887 : ℤ := 20629956233144252857235346735220368000
def mw888 : ℤ := 649116956164812912899896867042360320000
def mw889 : ℤ := 53209340156747107126957731407442720000
def mw890 : ℤ := 9419269790741349806415862036674624000
def mw891 : ℤ := 363488231703461060667748099350449376000
def mw892 : ℤ := 128648824711671880957941061063755753600
def mw893 : ℤ := 873243575404432158690399821201334864000
def mw894 : ℤ := 1108021296074167533851854605407189289600
def mw895 : ℤ := 766510448237172695020090981294702080000
def mw896 : ℤ := 71126645196782691519882316282301184000
def mw897 : ℤ := 5530096664049854265670850090948917056000
def mw898 : ℤ := 116575054889111348070283137320436856800
def mw899 : ℤ := 591465298533667444290382025811362726400
def mw900 : ℤ := 12522333402328150359965298588169536000
def mw901 : ℤ := 121536791792560715606789200637718528000
def mw902 : ℤ := 4348513270992151784274065813603631945600
def mw903 : ℤ := 3217962782689391674588850425975956480000
def mw904 : ℤ := 219767522658991180351481040357692736000
def mw905 : ℤ := 87733908401505557124704281995411607680
def mw906 : ℤ := 863187441708527809707309663620160000000
def mw907 : ℤ := 3162839001061317984860105259654980169600
def mw908 : ℤ := 3246447968265773092309191644875421760000
def mw909 : ℤ := 10974811758865567866278651437456320000
def mw910 : ℤ := 1916103483104590031988285991304031168000
def mw911 : ℤ := 1541498170155602275096710466450032000
def mw912 : ℤ := 89027508571261923002145809544519264000
def mw913 : ℤ := 2320247843312522752493248375810990080000
def mw914 : ℤ := 57093058140398948969812326772642795200
def mw915 : ℤ := 447044776060846552647415674788880864000
def mw916 : ℤ := 936740275217078568173305891259426726400
def mw917 : ℤ := 172637488341705561941461932724032000000
def mw918 : ℤ := 35090083869384477443215659422060592000
def mw919 : ℤ := 1873462023484188758188744893921195264000
def mw920 : ℤ := 681831760205566116887803903293564384000
def mw921 : ℤ := 4187269856880998789420740368439386057600
def mw922 : ℤ := 4676965356037230804946630584909931920000
def mw923 : ℤ := 595824395114295509729403939612644534400
def mw924 : ℤ := 27621998134672889910633909235845120000
def mw925 : ℤ := 17524544754896895066894168957632246400
def mw926 : ℤ := 115841818657709074840454098464991532400
def mw927 : ℤ := 2831254808803971215839975696674124800000
def mw928 : ℤ := 1342817543693871287171176278210701904000
def mw929 : ℤ := 2650623573151477582579787705262777225600
def mw930 : ℤ := 2728276547008143848141893653804239712000
def mw931 : ℤ := 53197922333444084272331973343109120000
def mw932 : ℤ := 5017881236140013863390532536556714112000
def mw933 : ℤ := 1065379836453766260052313508024353385600
def mw934 : ℤ := 1681316498959870467747897762799347648000
def mw935 : ℤ := 3224868282223059897066508903284917760000
def mw936 : ℤ := 469564704814454939401843012710537945600
def mw937 : ℤ := 182311353313424705751681710311317936000
def mw938 : ℤ := 24192522793623066201752276051352144000
def mw939 : ℤ := 86318744170852780970730966362016000000
def mw940 : ℤ := 13810999067336444955316954617922560000
def mw941 : ℤ := 127751741372862115836681830215783680000
def mw942 : ℤ := 44885746968843446104780102508248320000
def mw943 : ℤ := 352180476217079346360582342757025280000
def mw944 : ℤ := 111894668369623975332429030469280000000
def mw945 : ℤ := 63939810496927985904245160268160000000
def mw946 : ℤ := 154350702539584157972847816887338240000
def mw947 : ℤ := 5498823702735806787765083783061760000
def mw948 : ℤ := 181844821053263191911673235802647040000
def mw949 : ℤ := 141562740440198560791998784833706240000
def mw950 : ℤ := 31074747901507001149463147890325760000
def mw951 : ℤ := 296936479947733566539314524285335040000
def mw952 : ℤ := 30211560459798473339755838226705600000
def mw953 : ℤ := 68191807894973696966877463425992640000
def mw954 : ℤ := 185585299967333479087071577678334400000
def mw955 : ℤ := 109106892631957915147003941481588224000
def mw956 : ℤ := 125680091512761649093384287023095296000
def mw957 : ℤ := 62840045756380824546692143511547648000
def mw958 : ℤ := 196806736709544340613266603305396480000
def mw959 : ℤ := 117393492072359782120194114252341760000
def mw960 : ℤ := 10076117996597600891525015528640000000
def mw961 : ℤ := 43663177985256270529941733957440000000
def mw962 : ℤ := -35727486112457741993994639777786645600
def mw963 : ℤ := 128053856977460100570079388598050736000
def mw964 : ℤ := 19054659259977462396797141214819544320
def mw965 : ℤ := 185013336529332434911894625221388300160
def mw966 : ℤ := 118526527347471369371680817990640963840
def mw967 : ℤ := 104182487227081651967728286250909322800
def mw968 : ℤ := 44653505101058018893539610087098700800
def mw969 : ℤ := 136110530418822587601762430022361926400
def mw970 : ℤ := 193470107876602942980057610861490649600
def mw971 : ℤ := 13020387209310863149122298835911656000
def mw972 : ℤ := 15659401519579314540025291583652705600
def mw973 : ℤ := 66283010727127740394786488620944742400
def mw974 : ℤ := 128397908854632612270120450770363356800
def mw975 : ℤ := 162619621619843041653489693853496371200
def mw976 : ℤ := 23372023083769289871667270835651275200
def mw977 : ℤ := 151769931938401902141787721606014632000
def mw978 : ℤ := 256107713954920201140158777196101472000
def mw979 : ℤ := 52168891008259149499185527795043420000
def mw980 : ℤ := 56162290860534114253948515526640296800
def mw981 : ℤ := 41544158901819603813152195439716812800
def mw982 : ℤ := 122507140797154521625067490940066166400
def mw983 : ℤ := 195024780976222150520251318185181593600
def mw984 : ℤ := 13992057896572867861743365913218496000
def mw985 : ℤ := 22266762192960946585848547709339217600
def mw986 : ℤ := 156121835290349063182395407826766272000
def mw987 : ℤ := 38728343217989281062201293574424512000
def mw988 : ℤ := -58696746036179891060097057126170880000
def mw989 : ℤ := 49992939332285568978881684684667600000
def mw990 : ℤ := 50816605853038823917451613397397433600
def mw991 : ℤ := 31430130511624865086089666026764573200
def mw992 : ℤ := 145645125119807441487032185817844747600
def mw993 : ℤ := 248262546628821714969465733752855000000
def mw994 : ℤ := -27266615524555025974007391099406306800
def mw995 : ℤ := 8086098650119082197428796648981502400
def mw996 : ℤ := 1413157144406201853537736035315970560
def mw997 : ℤ := 47041711995760230794172999131453487840
def mw998 : ℤ := 114982577967639508757639779801741008480
def mw999 : ℤ := -74281286513727887695064751626205232320
def mw1000 : ℤ := -100814282459492443669187636103298991520
def mw1001 : ℤ := 43206160064691452437518628316003078400
def mw1002 : ℤ := 39040576299972236566022651108158928400
def mw1003 : ℤ := 138985985055003491442090823871624686800
def mw1004 : ℤ := 307243501488513843938946368133661252800
def mw1005 : ℤ := -13472682533175415166628855639379038000
def mw1006 : ℤ := 53772570463732212875014636971845503680
def mw1007 : ℤ := 37140643256863943847532375813102616160
def mw1008 : ℤ := 71528804972929128835221640035573657600
def mw1009 : ℤ := 41310629685685933968426817390202707200
def mw1010 : ℤ := 43371613645887083300826285603924014400
def mw1011 : ℤ := 2752212103166154220504240979574233856
def mw1012 : ℤ := 107898430213565976213413707952520000000
def mw1013 : ℤ := 31041576239722709529536932351155030144
def mw1014 : ℤ := 53949215106782988106706853976260000000
def mw1015 : ℤ := 38428426986921633341938387800682484928
def mw1016 : ℤ := 9829328939879122216086574927050835200
def mw1017 : ℤ := 102983765743626415105370420488994582400
def mw1018 : ℤ := 38708452812828424858084460794254681600
def mw1019 : ℤ := 34594988700368775677664623579132659200
def mw1020 : ℤ := 82544972889112044560135458006294379520
def mw1021 : ℤ := 42687650675208798434041044636542797440
def mw1022 : ℤ := 42683103151125651068019171980753969280
def mw1023 : ℤ := 84182355252624174641705374944556104000
def mw1024 : ℤ := 3560648197047677215042652362433160000
def mw1025 : ℤ := 212236212230084275211784763542606840000
def mw1026 : ℤ := 134691768404198679426728599911289766400
def mw1027 : ℤ := 121415945550721521713430177284811705600
def mw1028 : ℤ := 60707972775360760856715088642405852800
def mw1029 : ℤ := 594243498894834696235966820523833856
def mw1030 : ℤ := 141097975057560005267218914462725430144
def mw1031 : ℤ := -215796860427131952426827415905040000000
def mw1032 : ℤ := 26974607553391494053353426988130000000
def mw1033 : ℤ := 10374835131394479526450823733027284928
def mw1034 : ℤ := 2122298210338695343699881501870835200
def mw1035 : ℤ := 142222793109039513799379851658716972800
def mw1036 : ℤ := 27239894829683830971315912175863854400
def mw1037 : ℤ := 9547138829362388342407869947297659200
def mw1038 : ℤ := 88175755104899139396468362676152980800
def mw1039 : ℤ := 131134501901854037145330685027264386600
def mw1040 : ℤ := -173565993808728741154330630881100490400
def mw1041 : ℤ := 580315916889487008042936348167806500
def mw1042 : ℤ := 20635430036547864996457036578750245400
def mw1043 : ℤ := 1603687895780942090284730353528084800
def mw1044 : ℤ := 114852420738521213021951062604614905600
def mw1045 : ℤ := -114852420738521213021951062604614905600
def mw1046 : ℤ := 46995224581827751298169499324165094400
def mw1047 : ℤ := 25236109922152684851219088325106273600
def mw1048 : ℤ := 5584607260601868926168002172286036480
def mw1049 : ℤ := 118852207019763092117720037133414364160
def mw1050 : ℤ := -118852207019763092117720037133414364160
def mw1051 : ℤ := 41599286485435404970858524252294126720
def mw1052 : ℤ := 24236163351842215077276844692906408960
def mw1053 : ℤ := 89971797090375317343939259855151334400
def mw1054 : ℤ := 116990671266229135808997369742652352000
def mw1055 : ℤ := -116990671266229135808997369742652352000
def mw1056 : ℤ := 55190185460536109085813526294737731200
def mw1057 : ℤ := 14368335883809423579767177431986828800
def mw1058 : ℤ := 20749670262788959052901647466054569856
def mw1059 : ℤ := 37349442684785973579804250721157284928
def mw1060 : ℤ := 19094277658724776684815739894595318400
def mw1061 : ℤ := 36787033659046219313723782123161513600
def mw1062 : ℤ := 41270860073095729992914073157500490800
def mw1063 : ℤ := 21215745953437352004499972926918051900
def mw1064 : ℤ := 14405242566231279651552921438446393856
def mw1065 : ℤ := 116497132968866962690560589049550870144
def mw1066 : ℤ := -172637488341705561941461932724032000000
def mw1067 : ℤ := 28070177686419299625450671837240564928
def mw1068 : ℤ := 112995119293503298843977117173953766400
def mw1069 : ℤ := 66690937806626294683115377029844416000
def mw1070 : ℤ := 144240563096423501278736585893966147200
def mw1071 : ℤ := -159299300780380303004838857318063116800
def mw1072 : ℤ := 7529368841978400863051135712048484800
def mw1073 : ℤ := 14856087472370867405899170513095846400
def mw1074 : ℤ := 130902375535098242342113510487997264000
def mw1075 : ℤ := -232061838231189031565058614776415385600
def mw1076 : ℤ := 13439512667118226096724625861469444800
def mw1077 : ℤ := -17756207117200994970995103094027315200
def mw1078 : ℤ := 14006807128095531081812066540771344800
def mw1079 : ℤ := 73736196321576320774935960766217919200
def mw1080 : ℤ := 71885115981026988091998146735037321600
def mw1081 : ℤ := 70175548124528643559893308403784759200
def mw1082 : ℤ := 12044904779208367574972205819444666000
def mw1083 : ℤ := 78155430905433264835797465219307306800
def mw1084 : ℤ := 69189977400737551355329247158265318400
def mw1085 : ℤ := 65994119885991355681679059795704666000
def mw1086 : ℤ := 93685786654382591496605843021584742400
def mw1087 : ℤ := 20051051428378278920302766090551005600
def mw1088 : ℤ := 67691952021293572936445261216438258400
def mw1089 : ℤ := 83973604581592483768979545834596643200
def mw1090 : ℤ := 64131303824245895721402608854005098400
def mw1091 : ℤ := -297125146054911550780259006504820929280
def mw1092 : ℤ := -26532995945764555974122884477093759200
def mw1093 : ℤ := 82941275018906839333857761957039385600
def mw1094 : ℤ := 41875840687938400500884805752908761600
def mw1095 : ℤ := 130480191891104999637504359937375187200
def mw1096 : ℤ := -338452116517486193126564553533178739200
def mw1097 : ℤ := 703639406655404507681917584370128000
def mw1098 : ℤ := 43159372085426390485365483181008000000
def mw1099 : ℤ := 69054995336682224776584773089612800000
def mw1100 : ℤ := 82700451606978678097163339552868480000
def mw1101 : ℤ := 131354662105582505201309463839140704000
def mw1102 : ℤ := 174446634623642613378245746128605760000
def mw1103 : ℤ := 1130716426210657147989883377858600000
def mw1104 : ℤ := 20415269832819396940478257766873928000
def mw1105 : ℤ := 28565062623226087457955925166845056000
def mw1106 : ℤ := 234182752935523594773593111740149408000
def mw1107 : ℤ := 143760647567892215185074412126446528000
def mw1108 : ℤ := 6591788873883108266220074468526192000
def mw1109 : ℤ := 27314085002481340438215928624494048000
def mw1110 : ℤ := 31382661033698550621881128501676832000
def mw1111 : ℤ := 31036983450932253057788453092542378000
def mw1112 : ℤ := 26111420111682966243646117324509840000
def mw1113 : ℤ := 138714221882560419019964662943759712000
def mw1114 : ℤ := 82286143298138131966602160910599680000
def mw1115 : ℤ := 130146262871464245653839359465856704000
def mw1116 : ℤ := 174653788778062886443526335449740160000
def mw1117 : ℤ := 1260187772723327813790251703567600000
def mw1118 : ℤ := 20993575180575992581053236288374128000
def mw1119 : ℤ := 43201823926821891853056006607087680000
def mw1120 : ℤ := 53896150305038611397093699693660400000
def mw1121 : ℤ := 98564685352075075503857290671801024000
def mw1122 : ℤ := 151079028219690117382624452846567840000
def mw1123 : ℤ := 26257171433807520939383581087383408000
def mw1124 : ℤ := 26266956716745540594263189160124416000
def mw1125 : ℤ := 36033189724679855709187495571253264000
def mw1126 : ℤ := 144110772048789111279332909303015184000
def mw1127 : ℤ := 278949608049188319123451264049446272000
def mw1128 : ℤ := -22663556311500035350909561554917616000
def mw1129 : ℤ := 1948686366045761366631690589663248000
def mw1130 : ℤ := 39897118857452092280402685279878016000
def mw1131 : ℤ := 44636464388694862642493939803668360000
def mw1132 : ℤ := 122198320788835613212676957785096392000
def mw1133 : ℤ := -79091781727858623998422870281775488000
def mw1134 : ℤ := -93598539638296339214150458119943608000
def mw1135 : ℤ := 24638203933184904228123268667271552000
def mw1136 : ℤ := 37880079041753077302935441130113208000
def mw1137 : ℤ := 142467476829660969231352453805761848000
def mw1138 : ℤ := 293317534389883932781899848397112608000
def mw1139 : ℤ := -19275168824271211482064905529607640000
def mw1140 : ℤ := 65381495994591506425764812619517824000
def mw1141 : ℤ := 45776528107459049803486252398820272000
def mw1142 : ℤ := 41138664435000525383296568099615232000
def mw1143 : ℤ := 52340924265391659091660194611002917888
def mw1144 : ℤ := 38912144597243750250481636712131364736
def mw1145 : ℤ := 44570856190108175159798875942959685632
def mw1146 : ℤ := -43871501724835925928374013653494632000
def mw1147 : ℤ := 48164132872452434726048464610677687680
def mw1148 : ℤ := 48761947178779854004975191186391680000
def mw1149 : ℤ := 144469890597650866717145101342313760000
def mw1150 : ℤ := 15508058150846418498175476635832384000
def mw1151 : ℤ := 47853971709435506356084955077961040000
def mw1152 : ℤ := 40099942634012297106997216760044848000
def mw1153 : ℤ := 57402666652024992457576505077621632000
def mw1154 : ℤ := 39544862395572916921221175520458704000
def mw1155 : ℤ := 44254497290943591824429106538796016000
def mw1156 : ℤ := 43871501724835925928374013653494632000
def mw1157 : ℤ := -19421717438441875718414467431453600000
def mw1158 : ℤ := 8878499400430571756989470825807360000
def mw1159 : ℤ := 78633293127355067293586955678426504000
def mw1160 : ℤ := 11329335172424427502408439335014600000
def mw1161 : ℤ := 202247900404599881985171608863573560000
def mw1162 : ℤ := 96029602890073718829938200077742800000
def mw1163 : ℤ := 39759741545774342496364386659673216000
def mw1164 : ℤ := 136722250863233047151409332950790112000
def mw1165 : ℤ := -195916989654244781178645222575203392000
def mw1166 : ℤ := 14549688320337012023239556156982120000
def mw1167 : ℤ := 15047681075168854990378388655224520000
def mw1168 : ℤ := 50369864515164959455787209904448403200
def mw1169 : ℤ := 178278418273270791177899201375789745600
def mw1170 : ℤ := 37269556441501869063795940242906441600
def mw1171 : ℤ := -154663048513861651183990054495248201600
def mw1172 : ℤ := 33335579675915253571054876450957562400
def mw1173 : ℤ := 25361166360264637489042180675213317600
def mw1174 : ℤ := 32121710734030892944462981546845696000
def mw1175 : ℤ := 48872187895873690129181064879483360000
def mw1176 : ℤ := 20686333448471842536399638847241200000
def mw1177 : ℤ := 46820382949307638592568548928933504000
def mw1178 : ℤ := -117393492072359782120194114252341760000
def mw1179 : ℤ := 60483407026636907351935679033092608000
def mw1180 : ℤ := 8873703914643302158046652438787248000
def mw1181 : ℤ := 20800032869557105608108397378201920000
def mw1182 : ℤ := 76704645979371750664386084294065976000
def mw1183 : ℤ := 7477709273252423977319290650490128000
def mw1184 : ℤ := -51349210998088349905693304303984760000
def mw1185 : ℤ := 67570449950823193218143709564958128000
def mw1186 : ℤ := -8873703914643302158046652438787248000
def mw1187 : ℤ := 7417488163309064953024087452579120000
def mw1188 : ℤ := 123484887371789177389089423035418144000
def mw1189 : ℤ := 24576300484958192276186254844306928000
def mw1190 : ℤ := 98928474048478191390871915031400504000
def mw1191 : ℤ := 31524324694063526050352371673461260000
def mw1192 : ℤ := 137207240473910947552183984822689516000
def mw1193 : ℤ := -166332623402892856731391458389339748000
def mw1194 : ℤ := 14562691464490954589603736783325116000
def mw1195 : ℤ := 64405898062918750433073473673272640000
def mw1196 : ℤ := 27391057634917538172071865860929200000
def mw1197 : ℤ := 114467740954147719438870390971439744000
def mw1198 : ℤ := -161681065287738546672633186379660320000
def mw1199 : ℤ := 23606662166795413616881397704110288000
def mw1200 : ℤ := 15116570072920593267499260484148052000
def mw1201 : ℤ := 72626433376751258589248766822841212000
def mw1202 : ℤ := 74104641870677112463372534621790736000
def mw1203 : ℤ := 69065785179703581374206114460408052000
def mw1204 : ℤ := 77389172037650703518813931432376896000
def mw1205 : ℤ := 21069589841924021918914760564876496000
def mw1206 : ℤ := 66673413607747829937833266742112768000
def mw1207 : ℤ := 86010681408683969766203534783247624000
def mw1208 : ℤ := 63112765410700152722790614379679608000
def mw1209 : ℤ := -316367126911434495993691481127101952000
def mw1210 : ℤ := -14506757910437715215727587838168120000
def mw1211 : ℤ := 64308806149422692591810695291510656000
def mw1212 : ℤ := 42652193557500239948470100197305792000
def mw1213 : ℤ := 128151133282419481294748476604184096000
def mw1214 : ℤ := -332241293560991477545882197978002496000
def mw1215 : ℤ := 4585403754464601745608389806355280000
def mw1216 : ℤ := 64382993308434818006543959535268684000
def mw1217 : ℤ := 99317331528345905634558688355354880000
def mw1218 : ℤ := 16248234196866405829784652491673600000
def mw1219 : ℤ := 48744702590599217489353957475020800000
def mw1220 : ℤ := 166138194662958999609548071727362560000
def mw1221 : ℤ := 30297879203969326120726569193067616000
def mw1222 : ℤ := 70026081208604318562505496461185480000
def mw1223 : ℤ := 88886726809935651204610212611285976000
def mw1224 : ℤ := 144627055858263834516459734139557808000
def mw1225 : ℤ := 27870164524164091655924760764135916000
def mw1226 : ℤ := 16362796941887280292764188810999658000
def mw1227 : ℤ := 4952537946802678308195689195020668000
def mw1228 : ℤ := 37494704499214176734161263513500700000
def mw1229 : ℤ := 143623600457277670937674986655599372000
def mw1230 : ℤ := 288693039879417125956609716997762512000
def mw1231 : ℤ := -21202041536965714325935793612670180000
def mw1232 : ℤ := 41735112806607319599348422236034736000
def mw1233 : ℤ := -84894484892033710084713905417042736000
def mw1234 : ℤ := 64410490005166662239191893996327552000
def mw1235 : ℤ := 45897903856137155326807867226719056000
def mw1236 : ℤ := 41077976560661472621635760685665840000
def mw1237 : ℤ := 53254554737027077631275733342203776000
def mw1238 : ℤ := 39026348406198177567933579053531472000
def mw1239 : ℤ := 44513754285630961501072904772259632000
def mw1240 : ℤ := 61656245836323414979093547401440000000
def mw1241 : ℤ := 154140614590808537447733868503600000000
def mw1242 : ℤ := 46242184377242561234320160551080000000
def mw1243 : ℤ := 59485945982884830771829454532909312000
def mw1244 : ℤ := 68660395363329754920718574386243584000
def mw1245 : ℤ := -186053887435689537040912688638585344000
def mw1246 : ℤ := 8385249433739984437156722446595840000
def mw1247 : ℤ := 50311496602439906622940334679575040000
def mw1248 : ℤ := 48376261186252305435284035960512342000
def mw1249 : ℤ := 47428103730750594419308663001879572500
def mw1250 : ℤ := 102445513296647885690528312686869520500
def mw1251 : ℤ := -153666246849405324173738467523280171000
def mw1252 : ℤ := 25610366776378719241605077418205325250
def mw1253 : ℤ := 49540565173019803478609150175770368000
def mw1254 : ℤ := 60244089450205548318979790004660352000
def mw1255 : ℤ := 9314431894139984346600913722064208000
def mw1256 : ℤ := 2026402131301229398433853573224424000
def mw1257 : ℤ := -45897903856137155326807867226719056000
def mw1258 : ℤ := 126159565162023182900182644187809306750
def mw1259 : ℤ := 51220733552757438483210154836410650500
def mw1260 : ℤ := 13753340843691070636777911667735432125
def mw1261 : ℤ := 1669404512264292783973936889441389440
def mw1262 : ℤ := 129232971022833949558139573598555874560
def mw1263 : ℤ := 21702258659435806191661179562738062720
def mw1264 : ℤ := 88927188721265738445690242751768171000
def mw1265 : ℤ := 6521111376032393687398190974380427500
def mw1266 : ℤ := 132206597810304721079593148682873349500
def mw1267 : ℤ := -171333266066499083203982294529155914500
def mw1268 : ℤ := 19563334128097181062194572923141282500
def mw1269 : ℤ := 22578003423212998536885897945512316000
def mw1270 : ℤ := 65165000026458853319862129361476948000
def mw1271 : ℤ := 61604351829411176104819476999043788000
def mw1272 : ℤ := -339577939568134840338855621668170944000
def mw1273 : ℤ := 42933406786549812524709119394720000000
def mw1274 : ℤ := 43542835197619943284599332526338736000
def mw1275 : ℤ := 125479208362060371286360779617085264000
def mw1276 : ℤ := -325116160440033850856848339345738944000
def mw1277 : ℤ := 9038611955063118426254551451520000000
def mw1278 : ℤ := 21579686042713195242682741590504000000
def mw1279 : ℤ := 12214102300175668507358431740225264000
def mw1280 : ℤ := 25645930493727465027240541308347846400
def mw1281 : ℤ := 85023963008289989256170001866585760000
def mw1282 : ℤ := -302115604597984733397558382267056000000
def mw1283 : ℤ := 10660364905100318449885274345708976000
def mw1284 : ℤ := -431593720854263904853654831810080000000
def mw1285 : ℤ := 1424259278819070886017060944973264000
def mw1286 : ℤ := -863187441708527809707309663620160000000
def mw1287 : ℤ := 508231459959367520951377709946686599680
def mw1288 : ℤ := 18644848740904200689677888734195456000
def mw1289 : ℤ := 480900671792833956813033349668577920
def mw1290 : ℤ := 13852432064538454290182905481776327680000
def mw1291 : ℤ := 75593640207624322935117643791535512000
def mw1292 : ℤ := 107574734922925278284773466828662440000
def mw1293 : ℤ := 37052320935338556231686267310895368000
def mw1294 : ℤ := 6042312091959694667951167645341120000
def mw1295 : ℤ := 33793788342888863750041173330729264000
def mw1296 : ℤ := 157747504972233457224010841026584240000
def mw1297 : ℤ := 25679826390828702338792462492699760000
def mw1298 : ℤ := 1993833512230442961252429226513026576000
def wb0 : Weights := [(32,mw8),(34,mw9),(35,mw10),(41,mw11),(44,mw12),(46,mw1),(48,mw13),(52,mw14),(59,mw1),(60,mw15),(62,mw16),(63,mw17)]
def wb0q : List (ℤ × Form) := [(mw8,RowTable.r1997.form),(mw9,RowTable.r1101.form),(mw10,RowTable.r16.form),(mw11,RowTable.r239.form),(mw12,RowTable.r1919.form),(mw1,RowTable.r2613.form),(mw13,RowTable.r2615.form),(mw14,RowTable.r1878.form),(mw1,RowTable.r2618.form),(mw15,RowTable.r1948.form),(mw16,RowTable.r1866.form),(mw17,RowTable.r294.form)]
theorem wb0_scan_common : scanOk common rows.toList 0 wb0 wb0q = true := by decide +kernel
theorem wb0_valid_common : valid rows common wb0 = true := (scan_valid_pairs rows common wb0 wb0q wb0_scan_common).1
theorem wb0q_eq : pairs rows wb0 = wb0q := (scan_valid_pairs rows common wb0 wb0q wb0_scan_common).2
def wb1 : Weights := [(64,mw18),(65,mw19),(69,mw20),(71,mw21),(74,mw22),(75,mw23),(77,mw24),(78,mw25),(79,mw1),(81,mw26),(82,mw27),(84,mw28),(85,mw29),(86,mw27),(88,mw1),(89,mw7),(91,mw30),(93,mw24)]
def wb1q : List (ℤ × Form) := [(mw18,RowTable.r2619.form),(mw19,RowTable.r2620.form),(mw20,RowTable.r185.form),(mw21,RowTable.r379.form),(mw22,RowTable.r2624.form),(mw23,RowTable.r1090.form),(mw24,RowTable.r266.form),(mw25,RowTable.r1088.form),(mw1,RowTable.r1954.form),(mw26,RowTable.r2015.form),(mw27,RowTable.r1242.form),(mw28,RowTable.r9.form),(mw29,RowTable.r73.form),(mw27,RowTable.r2625.form),(mw1,RowTable.r1103.form),(mw7,RowTable.r2626.form),(mw30,RowTable.r26.form),(mw24,RowTable.r2022.form)]
theorem wb1_scan_common : scanOk common rows.toList 0 wb1 wb1q = true := by decide +kernel
theorem wb1_valid_common : valid rows common wb1 = true := (scan_valid_pairs rows common wb1 wb1q wb1_scan_common).1
theorem wb1q_eq : pairs rows wb1 = wb1q := (scan_valid_pairs rows common wb1 wb1q wb1_scan_common).2
def wb2 : Weights := [(97,mw31),(102,mw1),(103,mw32),(105,mw33),(107,mw34),(108,mw35),(118,mw36),(119,mw37),(120,mw38)]
def wb2q : List (ℤ × Form) := [(mw31,RowTable.r101.form),(mw1,RowTable.r2630.form),(mw32,RowTable.r137.form),(mw33,RowTable.r2631.form),(mw34,RowTable.r172.form),(mw35,RowTable.r124.form),(mw36,RowTable.r1982.form),(mw37,RowTable.r1879.form),(mw38,RowTable.r458.form)]
theorem wb2_scan_common : scanOk common rows.toList 0 wb2 wb2q = true := by decide +kernel
theorem wb2_valid_common : valid rows common wb2 = true := (scan_valid_pairs rows common wb2 wb2q wb2_scan_common).1
theorem wb2q_eq : pairs rows wb2 = wb2q := (scan_valid_pairs rows common wb2 wb2q wb2_scan_common).2
def wb3 : Weights := [(131,mw39),(132,mw40),(133,mw41),(138,mw3),(140,mw24),(145,mw42),(148,mw43),(151,mw1),(154,mw44),(157,mw45)]
def wb3q : List (ℤ × Form) := [(mw39,RowTable.r2642.form),(mw40,RowTable.r50.form),(mw41,RowTable.r2027.form),(mw3,RowTable.r2646.form),(mw24,RowTable.r393.form),(mw42,RowTable.r1923.form),(mw43,RowTable.r197.form),(mw1,RowTable.r1343.form),(mw44,RowTable.r1074.form),(mw45,RowTable.r1130.form)]
theorem wb3_scan_common : scanOk common rows.toList 0 wb3 wb3q = true := by decide +kernel
theorem wb3_valid_common : valid rows common wb3 = true := (scan_valid_pairs rows common wb3 wb3q wb3_scan_common).1
theorem wb3q_eq : pairs rows wb3 = wb3q := (scan_valid_pairs rows common wb3 wb3q wb3_scan_common).2
def wb4 : Weights := [(163,mw46),(168,mw20),(169,mw47),(173,mw48),(174,mw1),(181,mw17),(182,mw49),(186,mw50),(187,mw51),(188,mw52),(189,mw17),(191,mw27)]
def wb4q : List (ℤ × Form) := [(mw46,RowTable.r1075.form),(mw20,RowTable.r326.form),(mw47,RowTable.r2657.form),(mw48,RowTable.r1896.form),(mw1,RowTable.r473.form),(mw17,RowTable.r2011.form),(mw49,RowTable.r1293.form),(mw50,RowTable.r70.form),(mw51,RowTable.r229.form),(mw52,RowTable.r293.form),(mw17,RowTable.r290.form),(mw27,RowTable.r2664.form)]
theorem wb4_scan_common : scanOk common rows.toList 0 wb4 wb4q = true := by decide +kernel
theorem wb4_valid_common : valid rows common wb4 = true := (scan_valid_pairs rows common wb4 wb4q wb4_scan_common).1
theorem wb4q_eq : pairs rows wb4 = wb4q := (scan_valid_pairs rows common wb4 wb4q wb4_scan_common).2
def wb5 : Weights := [(192,mw22),(194,mw1),(195,mw53),(196,mw54),(197,mw55),(200,mw18),(203,mw56),(204,mw57),(205,mw42),(208,mw58),(210,mw59),(212,mw60),(213,mw61),(214,mw62),(215,mw63),(216,mw64),(217,mw65)]
def wb5q : List (ℤ × Form) := [(mw22,RowTable.r2665.form),(mw1,RowTable.r160.form),(mw53,RowTable.r356.form),(mw54,RowTable.r1233.form),(mw55,RowTable.r1927.form),(mw18,RowTable.r2667.form),(mw56,RowTable.r1143.form),(mw57,RowTable.r2669.form),(mw42,RowTable.r1953.form),(mw58,RowTable.r1904.form),(mw59,RowTable.r1064.form),(mw60,RowTable.r2671.form),(mw61,RowTable.r196.form),(mw62,RowTable.r1323.form),(mw63,RowTable.r1933.form),(mw64,RowTable.r2672.form),(mw65,RowTable.r2673.form)]
theorem wb5_scan_common : scanOk common rows.toList 0 wb5 wb5q = true := by decide +kernel
theorem wb5_valid_common : valid rows common wb5 = true := (scan_valid_pairs rows common wb5 wb5q wb5_scan_common).1
theorem wb5q_eq : pairs rows wb5 = wb5q := (scan_valid_pairs rows common wb5 wb5q wb5_scan_common).2
def wb6 : Weights := [(224,mw66),(225,mw67),(226,mw68),(228,mw69),(229,mw70),(230,mw71),(232,mw31),(234,mw72),(235,mw73),(236,mw0),(239,mw15),(241,mw17),(242,mw74),(247,mw41),(248,mw75),(249,mw1),(250,mw76),(251,mw24),(253,mw77),(254,mw78)]
def wb6q : List (ℤ × Form) := [(mw66,RowTable.r184.form),(mw67,RowTable.r2676.form),(mw68,RowTable.r1183.form),(mw69,RowTable.r286.form),(mw70,RowTable.r21.form),(mw71,RowTable.r1221.form),(mw31,RowTable.r1875.form),(mw72,RowTable.r1930.form),(mw73,RowTable.r58.form),(mw0,RowTable.r2677.form),(mw15,RowTable.r1874.form),(mw17,RowTable.r2031.form),(mw74,RowTable.r319.form),(mw41,RowTable.r2008.form),(mw75,RowTable.r2680.form),(mw1,RowTable.r1068.form),(mw76,RowTable.r426.form),(mw24,RowTable.r92.form),(mw77,RowTable.r296.form),(mw78,RowTable.r1071.form)]
theorem wb6_scan_common : scanOk common rows.toList 0 wb6 wb6q = true := by decide +kernel
theorem wb6_valid_common : valid rows common wb6 = true := (scan_valid_pairs rows common wb6 wb6q wb6_scan_common).1
theorem wb6q_eq : pairs rows wb6 = wb6q := (scan_valid_pairs rows common wb6 wb6q wb6_scan_common).2
def wb7 : Weights := [(256,mw17),(257,mw24),(258,mw46),(263,mw48),(264,mw1),(267,mw78),(268,mw49),(269,mw1),(270,mw79),(272,mw80),(274,mw81),(275,mw82),(277,mw83),(281,mw84),(282,mw85),(285,mw86),(287,mw87)]
def wb7q : List (ℤ × Form) := [(mw17,RowTable.r247.form),(mw24,RowTable.r2009.form),(mw46,RowTable.r1082.form),(mw48,RowTable.r1931.form),(mw1,RowTable.r54.form),(mw78,RowTable.r2686.form),(mw49,RowTable.r2687.form),(mw1,RowTable.r2688.form),(mw79,RowTable.r2689.form),(mw80,RowTable.r267.form),(mw81,RowTable.r299.form),(mw82,RowTable.r252.form),(mw83,RowTable.r1959.form),(mw84,RowTable.r1141.form),(mw85,RowTable.r55.form),(mw86,RowTable.r430.form),(mw87,RowTable.r224.form)]
theorem wb7_scan_common : scanOk common rows.toList 0 wb7 wb7q = true := by decide +kernel
theorem wb7_valid_common : valid rows common wb7 = true := (scan_valid_pairs rows common wb7 wb7q wb7_scan_common).1
theorem wb7q_eq : pairs rows wb7 = wb7q := (scan_valid_pairs rows common wb7 wb7q wb7_scan_common).2
def wb8 : Weights := [(288,mw88),(292,mw89),(293,mw90),(298,mw91),(301,mw92),(302,mw17),(303,mw24),(311,mw93),(312,mw78),(314,mw84),(315,mw65),(319,mw94)]
def wb8q : List (ℤ × Form) := [(mw88,RowTable.r2692.form),(mw89,RowTable.r241.form),(mw90,RowTable.r415.form),(mw91,RowTable.r295.form),(mw92,RowTable.r1148.form),(mw17,RowTable.r284.form),(mw24,RowTable.r2050.form),(mw93,RowTable.r1981.form),(mw78,RowTable.r2698.form),(mw84,RowTable.r1994.form),(mw65,RowTable.r1991.form),(mw94,RowTable.r363.form)]
theorem wb8_scan_common : scanOk common rows.toList 0 wb8 wb8q = true := by decide +kernel
theorem wb8_valid_common : valid rows common wb8 = true := (scan_valid_pairs rows common wb8 wb8q wb8_scan_common).1
theorem wb8q_eq : pairs rows wb8 = wb8q := (scan_valid_pairs rows common wb8 wb8q wb8_scan_common).2
def wb9 : Weights := [(320,mw95),(324,mw96),(326,mw61),(328,mw17),(330,mw97),(331,mw98),(332,mw99),(336,mw100),(337,mw7),(339,mw26),(347,mw101),(348,mw102),(351,mw103)]
def wb9q : List (ℤ × Form) := [(mw95,RowTable.r2699.form),(mw96,RowTable.r373.form),(mw61,RowTable.r324.form),(mw17,RowTable.r2024.form),(mw97,RowTable.r2703.form),(mw98,RowTable.r2704.form),(mw99,RowTable.r1227.form),(mw100,RowTable.r2706.form),(mw7,RowTable.r1905.form),(mw26,RowTable.r2035.form),(mw101,RowTable.r68.form),(mw102,RowTable.r381.form),(mw103,RowTable.r352.form)]
theorem wb9_scan_common : scanOk common rows.toList 0 wb9 wb9q = true := by decide +kernel
theorem wb9_valid_common : valid rows common wb9 = true := (scan_valid_pairs rows common wb9 wb9q wb9_scan_common).1
theorem wb9q_eq : pairs rows wb9 = wb9q := (scan_valid_pairs rows common wb9 wb9q wb9_scan_common).2
def wb10 : Weights := [(354,mw104),(355,mw24),(356,mw105),(357,mw1),(359,mw106),(365,mw107),(370,mw108),(371,mw81),(378,mw109),(380,mw1),(383,mw41)]
def wb10q : List (ℤ × Form) := [(mw104,RowTable.r11.form),(mw24,RowTable.r322.form),(mw105,RowTable.r394.form),(mw1,RowTable.r461.form),(mw106,RowTable.r181.form),(mw107,RowTable.r2710.form),(mw108,RowTable.r168.form),(mw81,RowTable.r391.form),(mw109,RowTable.r35.form),(mw1,RowTable.r1153.form),(mw41,RowTable.r2021.form)]
theorem wb10_scan_common : scanOk common rows.toList 0 wb10 wb10q = true := by decide +kernel
theorem wb10_valid_common : valid rows common wb10 = true := (scan_valid_pairs rows common wb10 wb10q wb10_scan_common).1
theorem wb10q_eq : pairs rows wb10 = wb10q := (scan_valid_pairs rows common wb10 wb10q wb10_scan_common).2
def wb11 : Weights := [(386,mw110),(388,mw111),(390,mw112),(391,mw113),(392,mw75),(393,mw1),(395,mw114),(396,mw115),(399,mw116),(400,mw27),(402,mw80),(403,mw117),(405,mw111),(409,mw118),(412,mw1),(413,mw82),(415,mw41)]
def wb11q : List (ℤ × Form) := [(mw110,RowTable.r85.form),(mw111,RowTable.r1163.form),(mw112,RowTable.r1281.form),(mw113,RowTable.r1958.form),(mw75,RowTable.r2715.form),(mw1,RowTable.r2716.form),(mw114,RowTable.r2002.form),(mw115,RowTable.r1903.form),(mw116,RowTable.r212.form),(mw27,RowTable.r2718.form),(mw80,RowTable.r387.form),(mw117,RowTable.r383.form),(mw111,RowTable.r1170.form),(mw118,RowTable.r2720.form),(mw1,RowTable.r1987.form),(mw82,RowTable.r1165.form),(mw41,RowTable.r2049.form)]
theorem wb11_scan_common : scanOk common rows.toList 0 wb11 wb11q = true := by decide +kernel
theorem wb11_valid_common : valid rows common wb11 = true := (scan_valid_pairs rows common wb11 wb11q wb11_scan_common).1
theorem wb11q_eq : pairs rows wb11 = wb11q := (scan_valid_pairs rows common wb11 wb11q wb11_scan_common).2
def wb12 : Weights := [(418,mw7),(422,mw119),(423,mw120),(428,mw121),(431,mw122),(432,mw123),(433,mw3),(434,mw17),(437,mw11),(441,mw124),(442,mw125),(443,mw126)]
def wb12q : List (ℤ × Form) := [(mw7,RowTable.r2724.form),(mw119,RowTable.r127.form),(mw120,RowTable.r1093.form),(mw121,RowTable.r444.form),(mw122,RowTable.r109.form),(mw123,RowTable.r80.form),(mw3,RowTable.r1152.form),(mw17,RowTable.r2052.form),(mw11,RowTable.r56.form),(mw124,RowTable.r5.form),(mw125,RowTable.r2729.form),(mw126,RowTable.r2730.form)]
theorem wb12_scan_common : scanOk common rows.toList 0 wb12 wb12q = true := by decide +kernel
theorem wb12_valid_common : valid rows common wb12 = true := (scan_valid_pairs rows common wb12 wb12q wb12_scan_common).1
theorem wb12q_eq : pairs rows wb12 = wb12q := (scan_valid_pairs rows common wb12 wb12q wb12_scan_common).2
def wb13 : Weights := [(455,mw127),(459,mw80),(460,mw128),(462,mw129),(464,mw1),(467,mw130),(470,mw1),(475,mw131),(477,mw132),(479,mw133)]
def wb13q : List (ℤ × Form) := [(mw127,RowTable.r251.form),(mw80,RowTable.r219.form),(mw128,RowTable.r1902.form),(mw129,RowTable.r1102.form),(mw1,RowTable.r1156.form),(mw130,RowTable.r223.form),(mw1,RowTable.r2737.form),(mw131,RowTable.r405.form),(mw132,RowTable.r459.form),(mw133,RowTable.r1084.form)]
theorem wb13_scan_common : scanOk common rows.toList 0 wb13 wb13q = true := by decide +kernel
theorem wb13_valid_common : valid rows common wb13 = true := (scan_valid_pairs rows common wb13 wb13q wb13_scan_common).1
theorem wb13q_eq : pairs rows wb13 = wb13q := (scan_valid_pairs rows common wb13 wb13q wb13_scan_common).2
def wb14 : Weights := [(480,mw100),(481,mw1),(483,mw1),(485,mw1),(486,mw66),(493,mw134),(496,mw24),(500,mw135),(503,mw131),(504,mw111),(505,mw136),(507,mw7),(510,mw137)]
def wb14q : List (ℤ × Form) := [(mw100,RowTable.r2740.form),(mw1,RowTable.r2741.form),(mw1,RowTable.r1069.form),(mw1,RowTable.r2744.form),(mw66,RowTable.r236.form),(mw134,RowTable.r12.form),(mw24,RowTable.r2029.form),(mw135,RowTable.r3.form),(mw131,RowTable.r66.form),(mw111,RowTable.r1171.form),(mw136,RowTable.r232.form),(mw7,RowTable.r2749.form),(mw137,RowTable.r1043.form)]
theorem wb14_scan_common : scanOk common rows.toList 0 wb14 wb14q = true := by decide +kernel
theorem wb14_valid_common : valid rows common wb14 = true := (scan_valid_pairs rows common wb14 wb14q wb14_scan_common).1
theorem wb14q_eq : pairs rows wb14 = wb14q := (scan_valid_pairs rows common wb14 wb14q wb14_scan_common).2
def wb15 : Weights := [(514,mw138),(518,mw139),(520,mw140),(521,mw79),(523,mw141),(524,mw142),(527,mw143),(528,mw17),(530,mw88),(531,mw17),(532,mw144),(533,mw107),(535,mw145),(537,mw17),(542,mw27)]
def wb15q : List (ℤ × Form) := [(mw138,RowTable.r1159.form),(mw139,RowTable.r1880.form),(mw140,RowTable.r435.form),(mw79,RowTable.r2754.form),(mw141,RowTable.r1089.form),(mw142,RowTable.r1862.form),(mw143,RowTable.r318.form),(mw17,RowTable.r1289.form),(mw88,RowTable.r2758.form),(mw17,RowTable.r279.form),(mw144,RowTable.r202.form),(mw107,RowTable.r2759.form),(mw145,RowTable.r414.form),(mw17,RowTable.r376.form),(mw27,RowTable.r2763.form)]
theorem wb15_scan_common : scanOk common rows.toList 0 wb15 wb15q = true := by decide +kernel
theorem wb15_valid_common : valid rows common wb15 = true := (scan_valid_pairs rows common wb15 wb15q wb15_scan_common).1
theorem wb15q_eq : pairs rows wb15 = wb15q := (scan_valid_pairs rows common wb15 wb15q wb15_scan_common).2
def wb16 : Weights := [(546,mw1),(548,mw146),(549,mw147),(550,mw148),(551,mw149),(552,mw1),(553,mw150),(557,mw1),(559,mw78),(562,mw150),(566,mw78),(568,mw151),(569,mw152),(570,mw1),(571,mw47),(572,mw123)]
def wb16q : List (ℤ × Form) := [(mw1,RowTable.r1287.form),(mw146,RowTable.r163.form),(mw147,RowTable.r1.form),(mw148,RowTable.r1158.form),(mw149,RowTable.r1921.form),(mw1,RowTable.r2764.form),(mw150,RowTable.r23.form),(mw1,RowTable.r2766.form),(mw78,RowTable.r1113.form),(mw150,RowTable.r208.form),(mw78,RowTable.r1310.form),(mw151,RowTable.r1184.form),(mw152,RowTable.r1928.form),(mw1,RowTable.r1336.form),(mw47,RowTable.r2769.form),(mw123,RowTable.r248.form)]
theorem wb16_scan_common : scanOk common rows.toList 0 wb16 wb16q = true := by decide +kernel
theorem wb16_valid_common : valid rows common wb16 = true := (scan_valid_pairs rows common wb16 wb16q wb16_scan_common).1
theorem wb16q_eq : pairs rows wb16 = wb16q := (scan_valid_pairs rows common wb16 wb16q wb16_scan_common).2
def wb17 : Weights := [(576,mw153),(577,mw2),(579,mw154),(580,mw155),(581,mw17),(583,mw156),(585,mw157),(589,mw158),(590,mw17),(591,mw27),(593,mw159),(594,mw1),(597,mw160),(598,mw1),(599,mw161),(601,mw162),(604,mw163),(605,mw164),(606,mw65)]
def wb17q : List (ℤ × Form) := [(mw153,RowTable.r166.form),(mw2,RowTable.r1236.form),(mw154,RowTable.r242.form),(mw155,RowTable.r2770.form),(mw17,RowTable.r2037.form),(mw156,RowTable.r175.form),(mw157,RowTable.r2772.form),(mw158,RowTable.r1996.form),(mw17,RowTable.r1291.form),(mw27,RowTable.r2773.form),(mw159,RowTable.r2775.form),(mw1,RowTable.r257.form),(mw160,RowTable.r312.form),(mw1,RowTable.r1078.form),(mw161,RowTable.r2776.form),(mw162,RowTable.r130.form),(mw163,RowTable.r1192.form),(mw164,RowTable.r1094.form),(mw65,RowTable.r1992.form)]
theorem wb17_scan_common : scanOk common rows.toList 0 wb17 wb17q = true := by decide +kernel
theorem wb17_valid_common : valid rows common wb17 = true := (scan_valid_pairs rows common wb17 wb17q wb17_scan_common).1
theorem wb17q_eq : pairs rows wb17 = wb17q := (scan_valid_pairs rows common wb17 wb17q wb17_scan_common).2
def wb18 : Weights := [(609,mw92),(610,mw165),(611,mw166),(614,mw167),(620,mw168),(621,mw169),(623,mw170),(624,mw27),(626,mw1),(629,mw60),(632,mw171),(634,mw84),(638,mw172)]
def wb18q : List (ℤ × Form) := [(mw92,RowTable.r1147.form),(mw165,RowTable.r152.form),(mw166,RowTable.r1985.form),(mw167,RowTable.r20.form),(mw168,RowTable.r2780.form),(mw169,RowTable.r2781.form),(mw170,RowTable.r416.form),(mw27,RowTable.r2783.form),(mw1,RowTable.r1079.form),(mw60,RowTable.r2784.form),(mw171,RowTable.r1963.form),(mw84,RowTable.r1140.form),(mw172,RowTable.r112.form)]
theorem wb18_scan_common : scanOk common rows.toList 0 wb18 wb18q = true := by decide +kernel
theorem wb18_valid_common : valid rows common wb18 = true := (scan_valid_pairs rows common wb18 wb18q wb18_scan_common).1
theorem wb18q_eq : pairs rows wb18 = wb18q := (scan_valid_pairs rows common wb18 wb18q wb18_scan_common).2
def wb19 : Weights := [(641,mw173),(645,mw174),(647,mw163),(649,mw175),(650,mw176),(651,mw1),(652,mw177),(655,mw116),(658,mw137),(660,mw27),(662,mw178),(665,mw179),(667,mw6),(670,mw180)]
def wb19q : List (ℤ × Form) := [(mw173,RowTable.r1285.form),(mw174,RowTable.r1917.form),(mw163,RowTable.r1275.form),(mw175,RowTable.r314.form),(mw176,RowTable.r328.form),(mw1,RowTable.r1104.form),(mw177,RowTable.r1986.form),(mw116,RowTable.r231.form),(mw137,RowTable.r1111.form),(mw27,RowTable.r1247.form),(mw178,RowTable.r94.form),(mw179,RowTable.r1081.form),(mw6,RowTable.r1107.form),(mw180,RowTable.r1095.form)]
theorem wb19_scan_common : scanOk common rows.toList 0 wb19 wb19q = true := by decide +kernel
theorem wb19_valid_common : valid rows common wb19 = true := (scan_valid_pairs rows common wb19 wb19q wb19_scan_common).1
theorem wb19q_eq : pairs rows wb19 = wb19q := (scan_valid_pairs rows common wb19 wb19q wb19_scan_common).2
def wb20 : Weights := [(675,mw42),(676,mw181),(680,mw182),(681,mw1),(682,mw84),(683,mw183),(685,mw184),(686,mw185),(687,mw186),(688,mw1),(691,mw32),(693,mw187),(699,mw188),(700,mw189),(701,mw174),(702,mw190),(703,mw191)]
def wb20q : List (ℤ × Form) := [(mw42,RowTable.r2043.form),(mw181,RowTable.r2793.form),(mw182,RowTable.r46.form),(mw1,RowTable.r1286.form),(mw84,RowTable.r1999.form),(mw183,RowTable.r1956.form),(mw184,RowTable.r278.form),(mw185,RowTable.r1934.form),(mw186,RowTable.r392.form),(mw1,RowTable.r1185.form),(mw32,RowTable.r198.form),(mw187,RowTable.r2796.form),(mw188,RowTable.r1877.form),(mw189,RowTable.r1993.form),(mw174,RowTable.r1910.form),(mw190,RowTable.r2797.form),(mw191,RowTable.r78.form)]
theorem wb20_scan_common : scanOk common rows.toList 0 wb20 wb20q = true := by decide +kernel
theorem wb20_valid_common : valid rows common wb20 = true := (scan_valid_pairs rows common wb20 wb20q wb20_scan_common).1
theorem wb20q_eq : pairs rows wb20 = wb20q := (scan_valid_pairs rows common wb20 wb20q wb20_scan_common).2
def wb21 : Weights := [(704,mw192),(705,mw100),(707,mw60),(709,mw193),(710,mw154),(714,mw194),(716,mw195),(720,mw20),(721,mw1),(723,mw196),(733,mw54),(734,mw159),(735,mw2)]
def wb21q : List (ℤ × Form) := [(mw192,RowTable.r428.form),(mw100,RowTable.r2798.form),(mw60,RowTable.r2800.form),(mw193,RowTable.r1149.form),(mw154,RowTable.r154.form),(mw194,RowTable.r1100.form),(mw195,RowTable.r158.form),(mw20,RowTable.r48.form),(mw1,RowTable.r1229.form),(mw196,RowTable.r217.form),(mw54,RowTable.r1243.form),(mw159,RowTable.r2806.form),(mw2,RowTable.r1272.form)]
theorem wb21_scan_common : scanOk common rows.toList 0 wb21 wb21q = true := by decide +kernel
theorem wb21_valid_common : valid rows common wb21 = true := (scan_valid_pairs rows common wb21 wb21q wb21_scan_common).1
theorem wb21q_eq : pairs rows wb21 = wb21q := (scan_valid_pairs rows common wb21 wb21q wb21_scan_common).2
def wb22 : Weights := [(736,mw97),(741,mw42),(744,mw167),(746,mw197),(752,mw198),(754,mw78),(757,mw199),(759,mw17),(762,mw1)]
def wb22q : List (ℤ × Form) := [(mw97,RowTable.r2807.form),(mw42,RowTable.r2809.form),(mw167,RowTable.r1929.form),(mw197,RowTable.r2017.form),(mw198,RowTable.r1083.form),(mw78,RowTable.r1073.form),(mw199,RowTable.r0.form),(mw17,RowTable.r1284.form),(mw1,RowTable.r1155.form)]
theorem wb22_scan_common : scanOk common rows.toList 0 wb22 wb22q = true := by decide +kernel
theorem wb22_valid_common : valid rows common wb22 = true := (scan_valid_pairs rows common wb22 wb22q wb22_scan_common).1
theorem wb22q_eq : pairs rows wb22 = wb22q := (scan_valid_pairs rows common wb22 wb22q wb22_scan_common).2
def wb23 : Weights := [(769,mw200),(771,mw201),(772,mw27),(774,mw202),(775,mw24),(777,mw16),(778,mw191),(787,mw190),(790,mw116),(791,mw159),(794,mw203),(798,mw24)]
def wb23q : List (ℤ × Form) := [(mw200,RowTable.r1112.form),(mw201,RowTable.r434.form),(mw27,RowTable.r1239.form),(mw202,RowTable.r448.form),(mw24,RowTable.r1838.form),(mw16,RowTable.r1978.form),(mw191,RowTable.r177.form),(mw190,RowTable.r2823.form),(mw116,RowTable.r207.form),(mw159,RowTable.r2825.form),(mw203,RowTable.r275.form),(mw24,RowTable.r1839.form)]
theorem wb23_scan_common : scanOk common rows.toList 0 wb23 wb23q = true := by decide +kernel
theorem wb23_valid_common : valid rows common wb23 = true := (scan_valid_pairs rows common wb23 wb23q wb23_scan_common).1
theorem wb23q_eq : pairs rows wb23 = wb23q := (scan_valid_pairs rows common wb23 wb23q wb23_scan_common).2
def wb24 : Weights := [(800,mw204),(801,mw205),(802,mw1),(803,mw206),(805,mw17),(806,mw207),(807,mw208),(813,mw1),(814,mw209),(815,mw1),(816,mw52),(821,mw210),(823,mw49),(824,mw211),(825,mw212),(828,mw213),(829,mw36),(830,mw210),(831,mw214)]
def wb24q : List (ℤ × Form) := [(mw204,RowTable.r413.form),(mw205,RowTable.r246.form),(mw1,RowTable.r2828.form),(mw206,RowTable.r2829.form),(mw17,RowTable.r1292.form),(mw207,RowTable.r2830.form),(mw208,RowTable.r1072.form),(mw1,RowTable.r1105.form),(mw209,RowTable.r1065.form),(mw1,RowTable.r1150.form),(mw52,RowTable.r432.form),(mw210,RowTable.r436.form),(mw49,RowTable.r15.form),(mw211,RowTable.r1096.form),(mw212,RowTable.r281.form),(mw213,RowTable.r205.form),(mw36,RowTable.r477.form),(mw210,RowTable.r53.form),(mw214,RowTable.r429.form)]
theorem wb24_scan_common : scanOk common rows.toList 0 wb24 wb24q = true := by decide +kernel
theorem wb24_valid_common : valid rows common wb24 = true := (scan_valid_pairs rows common wb24 wb24q wb24_scan_common).1
theorem wb24q_eq : pairs rows wb24 = wb24q := (scan_valid_pairs rows common wb24 wb24q wb24_scan_common).2
def wb25 : Weights := [(832,mw215),(834,mw73),(835,mw216),(838,mw195),(839,mw13),(841,mw217),(843,mw218),(845,mw24),(847,mw3),(848,mw219),(852,mw197),(853,mw220),(854,mw67),(855,mw136),(857,mw221),(860,mw222),(861,mw49)]
def wb25q : List (ℤ × Form) := [(mw215,RowTable.r364.form),(mw73,RowTable.r119.form),(mw216,RowTable.r2836.form),(mw195,RowTable.r86.form),(mw13,RowTable.r1070.form),(mw217,RowTable.r156.form),(mw218,RowTable.r1066.form),(mw24,RowTable.r1841.form),(mw3,RowTable.r1157.form),(mw219,RowTable.r1962.form),(mw197,RowTable.r2840.form),(mw220,RowTable.r1091.form),(mw67,RowTable.r2841.form),(mw136,RowTable.r40.form),(mw221,RowTable.r1252.form),(mw222,RowTable.r332.form),(mw49,RowTable.r1300.form)]
theorem wb25_scan_common : scanOk common rows.toList 0 wb25 wb25q = true := by decide +kernel
theorem wb25_valid_common : valid rows common wb25 = true := (scan_valid_pairs rows common wb25 wb25q wb25_scan_common).1
theorem wb25q_eq : pairs rows wb25 = wb25q := (scan_valid_pairs rows common wb25 wb25q wb25_scan_common).2
def wb26 : Weights := [(869,mw223),(870,mw157),(871,mw126),(873,mw224),(875,mw225),(876,mw78),(879,mw159),(881,mw7),(882,mw170),(885,mw226),(887,mw227),(889,mw228),(890,mw123),(893,mw125)]
def wb26q : List (ℤ × Form) := [(mw223,RowTable.r1869.form),(mw157,RowTable.r2847.form),(mw126,RowTable.r2848.form),(mw224,RowTable.r1085.form),(mw225,RowTable.r1330.form),(mw78,RowTable.r2849.form),(mw159,RowTable.r2851.form),(mw7,RowTable.r2853.form),(mw170,RowTable.r88.form),(mw226,RowTable.r1355.form),(mw227,RowTable.r1840.form),(mw228,RowTable.r1144.form),(mw123,RowTable.r398.form),(mw125,RowTable.r2855.form)]
theorem wb26_scan_common : scanOk common rows.toList 0 wb26 wb26q = true := by decide +kernel
theorem wb26_valid_common : valid rows common wb26 = true := (scan_valid_pairs rows common wb26 wb26q wb26_scan_common).1
theorem wb26q_eq : pairs rows wb26 = wb26q := (scan_valid_pairs rows common wb26 wb26q wb26_scan_common).2
def wb27 : Weights := [(896,mw71),(899,mw229),(900,mw21),(902,mw6),(907,mw175),(909,mw13),(912,mw230),(913,mw231),(916,mw116),(917,mw111),(922,mw65),(923,mw1),(924,mw232),(927,mw233)]
def wb27q : List (ℤ × Form) := [(mw71,RowTable.r1214.form),(mw229,RowTable.r144.form),(mw21,RowTable.r465.form),(mw6,RowTable.r1856.form),(mw175,RowTable.r1957.form),(mw13,RowTable.r106.form),(mw230,RowTable.r254.form),(mw231,RowTable.r282.form),(mw116,RowTable.r470.form),(mw111,RowTable.r1164.form),(mw65,RowTable.r2862.form),(mw1,RowTable.r408.form),(mw232,RowTable.r1206.form),(mw233,RowTable.r316.form)]
theorem wb27_scan_common : scanOk common rows.toList 0 wb27 wb27q = true := by decide +kernel
theorem wb27_valid_common : valid rows common wb27 = true := (scan_valid_pairs rows common wb27 wb27q wb27_scan_common).1
theorem wb27q_eq : pairs rows wb27 = wb27q := (scan_valid_pairs rows common wb27 wb27q wb27_scan_common).2
def wb28 : Weights := [(928,mw134),(930,mw234),(935,mw235),(936,mw123),(938,mw236),(939,mw237),(940,mw238),(943,mw74),(948,mw239),(950,mw21),(951,mw1),(952,mw14)]
def wb28q : List (ℤ × Form) := [(mw134,RowTable.r72.form),(mw234,RowTable.r411.form),(mw235,RowTable.r2000.form),(mw123,RowTable.r255.form),(mw236,RowTable.r351.form),(mw237,RowTable.r2864.form),(mw238,RowTable.r1863.form),(mw74,RowTable.r455.form),(mw239,RowTable.r1053.form),(mw21,RowTable.r409.form),(mw1,RowTable.r1110.form),(mw14,RowTable.r1949.form)]
theorem wb28_scan_common : scanOk common rows.toList 0 wb28 wb28q = true := by decide +kernel
theorem wb28_valid_common : valid rows common wb28 = true := (scan_valid_pairs rows common wb28 wb28q wb28_scan_common).1
theorem wb28q_eq : pairs rows wb28 = wb28q := (scan_valid_pairs rows common wb28 wb28q wb28_scan_common).2
def wb29 : Weights := [(961,mw27),(963,mw13),(967,mw7),(969,mw240),(970,mw68),(971,mw27),(973,mw44),(977,mw149),(981,mw27),(982,mw241),(984,mw3),(986,mw242),(987,mw49)]
def wb29q : List (ℤ × Form) := [(mw27,RowTable.r1244.form),(mw13,RowTable.r1932.form),(mw7,RowTable.r2870.form),(mw240,RowTable.r139.form),(mw68,RowTable.r1182.form),(mw27,RowTable.r1114.form),(mw44,RowTable.r1080.form),(mw149,RowTable.r1961.form),(mw27,RowTable.r2874.form),(mw241,RowTable.r1092.form),(mw3,RowTable.r2875.form),(mw242,RowTable.r51.form),(mw49,RowTable.r2876.form)]
theorem wb29_scan_common : scanOk common rows.toList 0 wb29 wb29q = true := by decide +kernel
theorem wb29_valid_common : valid rows common wb29 = true := (scan_valid_pairs rows common wb29 wb29q wb29_scan_common).1
theorem wb29q_eq : pairs rows wb29 = wb29q := (scan_valid_pairs rows common wb29 wb29q wb29_scan_common).2
def wb30 : Weights := [(994,mw243),(995,mw140),(996,mw21),(997,mw244),(1005,mw245),(1006,mw27),(1007,mw159),(1010,mw246),(1018,mw54),(1019,mw247),(1020,mw192),(1021,mw91),(1023,mw248)]
def wb30q : List (ℤ × Form) := [(mw243,RowTable.r1228.form),(mw140,RowTable.r192.form),(mw21,RowTable.r334.form),(mw244,RowTable.r173.form),(mw245,RowTable.r1881.form),(mw27,RowTable.r2882.form),(mw159,RowTable.r2883.form),(mw246,RowTable.r438.form),(mw54,RowTable.r1240.form),(mw247,RowTable.r2884.form),(mw192,RowTable.r340.form),(mw91,RowTable.r71.form),(mw248,RowTable.r187.form)]
theorem wb30_scan_common : scanOk common rows.toList 0 wb30 wb30q = true := by decide +kernel
theorem wb30_valid_common : valid rows common wb30 = true := (scan_valid_pairs rows common wb30 wb30q wb30_scan_common).1
theorem wb30q_eq : pairs rows wb30 = wb30q := (scan_valid_pairs rows common wb30 wb30q wb30_scan_common).2
def wb31 : Weights := [(1026,mw4),(1029,mw161),(1033,mw1),(1034,mw116),(1036,mw249),(1037,mw250),(1038,mw251),(1040,mw252),(1041,mw1),(1042,mw27),(1046,mw253),(1048,mw254),(1049,mw132),(1050,mw27),(1051,mw7),(1052,mw255),(1054,mw256),(1055,mw49)]
def wb31q : List (ℤ × Form) := [(mw4,RowTable.r1920.form),(mw161,RowTable.r1960.form),(mw1,RowTable.r2887.form),(mw116,RowTable.r327.form),(mw249,RowTable.r1154.form),(mw250,RowTable.r1230.form),(mw251,RowTable.r421.form),(mw252,RowTable.r1098.form),(mw1,RowTable.r1288.form),(mw27,RowTable.r2889.form),(mw253,RowTable.r433.form),(mw254,RowTable.r410.form),(mw132,RowTable.r253.form),(mw27,RowTable.r2891.form),(mw7,RowTable.r2892.form),(mw255,RowTable.r447.form),(mw256,RowTable.r1087.form),(mw49,RowTable.r276.form)]
theorem wb31_scan_common : scanOk common rows.toList 0 wb31 wb31q = true := by decide +kernel
theorem wb31_valid_common : valid rows common wb31 = true := (scan_valid_pairs rows common wb31 wb31q wb31_scan_common).1
theorem wb31q_eq : pairs rows wb31 = wb31q := (scan_valid_pairs rows common wb31 wb31q wb31_scan_common).2
def wb32 : Weights := [(1056,mw257),(1057,mw258),(1060,mw259),(1061,mw1),(1065,mw1),(1067,mw260),(1069,mw20),(1071,mw261),(1077,mw203),(1078,mw162),(1081,mw262),(1082,mw263)]
def wb32q : List (ℤ × Form) := [(mw257,RowTable.r386.form),(mw258,RowTable.r2893.form),(mw259,RowTable.r1899.form),(mw1,RowTable.r1988.form),(mw1,RowTable.r1067.form),(mw260,RowTable.r1146.form),(mw20,RowTable.r476.form),(mw261,RowTable.r2897.form),(mw203,RowTable.r260.form),(mw162,RowTable.r320.form),(mw262,RowTable.r155.form),(mw263,RowTable.r1077.form)]
theorem wb32_scan_common : scanOk common rows.toList 0 wb32 wb32q = true := by decide +kernel
theorem wb32_valid_common : valid rows common wb32 = true := (scan_valid_pairs rows common wb32 wb32q wb32_scan_common).1
theorem wb32q_eq : pairs rows wb32 = wb32q := (scan_valid_pairs rows common wb32 wb32q wb32_scan_common).2
def wb33 : Weights := [(1088,mw156),(1093,mw102),(1095,mw264),(1097,mw98),(1098,mw265),(1099,mw266),(1102,mw267),(1103,mw268),(1107,mw269),(1110,mw27),(1111,mw7),(1113,mw266),(1114,mw270),(1115,mw82),(1116,mw136)]
def wb33q : List (ℤ × Form) := [(mw156,RowTable.r230.form),(mw102,RowTable.r2903.form),(mw264,RowTable.r1980.form),(mw98,RowTable.r2905.form),(mw265,RowTable.r2906.form),(mw266,RowTable.r341.form),(mw267,RowTable.r1998.form),(mw268,RowTable.r2908.form),(mw269,RowTable.r52.form),(mw27,RowTable.r1238.form),(mw7,RowTable.r2910.form),(mw266,RowTable.r133.form),(mw270,RowTable.r115.form),(mw82,RowTable.r1166.form),(mw136,RowTable.r33.form)]
theorem wb33_scan_common : scanOk common rows.toList 0 wb33 wb33q = true := by decide +kernel
theorem wb33_valid_common : valid rows common wb33 = true := (scan_valid_pairs rows common wb33 wb33q wb33_scan_common).1
theorem wb33q_eq : pairs rows wb33 = wb33q := (scan_valid_pairs rows common wb33 wb33q wb33_scan_common).2
def wb34 : Weights := [(1121,mw3),(1124,mw271),(1127,mw27),(1129,mw62),(1130,mw1),(1131,mw272),(1133,mw1),(1135,mw123),(1137,mw273),(1138,mw207),(1142,mw274),(1143,mw275),(1144,mw276),(1145,mw56),(1150,mw277)]
def wb34q : List (ℤ × Form) := [(mw3,RowTable.r2914.form),(mw271,RowTable.r1099.form),(mw27,RowTable.r1833.form),(mw62,RowTable.r1316.form),(mw1,RowTable.r1306.form),(mw272,RowTable.r1897.form),(mw1,RowTable.r2917.form),(mw123,RowTable.r105.form),(mw273,RowTable.r90.form),(mw207,RowTable.r2919.form),(mw274,RowTable.r480.form),(mw275,RowTable.r77.form),(mw276,RowTable.r1231.form),(mw56,RowTable.r1142.form),(mw277,RowTable.r1900.form)]
theorem wb34_scan_common : scanOk common rows.toList 0 wb34 wb34q = true := by decide +kernel
theorem wb34_valid_common : valid rows common wb34 = true := (scan_valid_pairs rows common wb34 wb34q wb34_scan_common).1
theorem wb34q_eq : pairs rows wb34 = wb34q := (scan_valid_pairs rows common wb34 wb34q wb34_scan_common).2
def wb35 : Weights := [(1153,mw278),(1156,mw17),(1158,mw155),(1159,mw279),(1161,mw112),(1164,mw54),(1168,mw51),(1169,mw280),(1170,mw198),(1172,mw24),(1174,mw3),(1175,mw281),(1176,mw282),(1178,mw283),(1179,mw95),(1180,mw2)]
def wb35q : List (ℤ × Form) := [(mw278,RowTable.r93.form),(mw17,RowTable.r2018.form),(mw155,RowTable.r2923.form),(mw279,RowTable.r1097.form),(mw112,RowTable.r1282.form),(mw54,RowTable.r1834.form),(mw51,RowTable.r1226.form),(mw280,RowTable.r199.form),(mw198,RowTable.r1076.form),(mw24,RowTable.r1842.form),(mw3,RowTable.r2924.form),(mw281,RowTable.r1901.form),(mw282,RowTable.r103.form),(mw283,RowTable.r2.form),(mw95,RowTable.r235.form),(mw2,RowTable.r1280.form)]
theorem wb35_scan_common : scanOk common rows.toList 0 wb35 wb35q = true := by decide +kernel
theorem wb35_valid_common : valid rows common wb35 = true := (scan_valid_pairs rows common wb35 wb35q wb35_scan_common).1
theorem wb35q_eq : pairs rows wb35 = wb35q := (scan_valid_pairs rows common wb35 wb35q wb35_scan_common).2
def wb36 : Weights := [(1184,mw227),(1185,mw7),(1186,mw248),(1187,mw223),(1188,mw60),(1191,mw284),(1192,mw77),(1193,mw285),(1194,mw105),(1195,mw286),(1196,mw80),(1197,mw27),(1201,mw287),(1209,mw288),(1210,mw289),(1212,mw290),(1213,mw291),(1214,mw292),(1215,mw293)]
def wb36q : List (ℤ × Form) := [(mw227,RowTable.r1843.form),(mw7,RowTable.r1906.form),(mw248,RowTable.r161.form),(mw223,RowTable.r2001.form),(mw60,RowTable.r2925.form),(mw284,RowTable.r87.form),(mw77,RowTable.r1086.form),(mw285,RowTable.r42.form),(mw105,RowTable.r13.form),(mw286,RowTable.r1351.form),(mw80,RowTable.r344.form),(mw27,RowTable.r1832.form),(mw287,RowTable.r2927.form),(mw288,RowTable.r2931.form),(mw289,RowTable.r2932.form),(mw290,RowTable.r2934.form),(mw291,RowTable.r2935.form),(mw292,RowTable.r2936.form),(mw293,RowTable.r2937.form)]
theorem wb36_scan_common : scanOk common rows.toList 0 wb36 wb36q = true := by decide +kernel
theorem wb36_valid_common : valid rows common wb36 = true := (scan_valid_pairs rows common wb36 wb36q wb36_scan_common).1
theorem wb36q_eq : pairs rows wb36 = wb36q := (scan_valid_pairs rows common wb36 wb36q wb36_scan_common).2
def wb37 : Weights := [(1216,mw294),(1218,mw295),(1219,mw296),(1220,mw297),(1221,mw288),(1223,mw298),(1224,mw299),(1225,mw300),(1229,mw301),(1230,mw302),(1231,mw303),(1233,mw304),(1235,mw305),(1237,mw306),(1238,mw288),(1240,mw301),(1241,mw302),(1242,mw303),(1245,mw307)]
def wb37q : List (ℤ × Form) := [(mw294,RowTable.r2938.form),(mw295,RowTable.r2940.form),(mw296,RowTable.r2941.form),(mw297,RowTable.r2942.form),(mw288,RowTable.r2943.form),(mw298,RowTable.r2945.form),(mw299,RowTable.r2946.form),(mw300,RowTable.r2947.form),(mw301,RowTable.r2951.form),(mw302,RowTable.r2952.form),(mw303,RowTable.r2953.form),(mw304,RowTable.r2955.form),(mw305,RowTable.r2957.form),(mw306,RowTable.r2959.form),(mw288,RowTable.r2960.form),(mw301,RowTable.r2962.form),(mw302,RowTable.r2963.form),(mw303,RowTable.r2964.form),(mw307,RowTable.r2967.form)]
theorem wb37_scan_common : scanOk common rows.toList 0 wb37 wb37q = true := by decide +kernel
theorem wb37_valid_common : valid rows common wb37 = true := (scan_valid_pairs rows common wb37 wb37q wb37_scan_common).1
theorem wb37q_eq : pairs rows wb37 = wb37q := (scan_valid_pairs rows common wb37 wb37q wb37_scan_common).2
def wb38 : Weights := [(1248,mw308),(1251,mw307),(1254,mw308),(1255,mw288),(1256,mw307),(1259,mw308),(1260,mw309),(1261,mw310),(1262,mw311),(1264,mw7),(1266,mw312),(1268,mw313),(1269,mw314),(1271,mw315),(1272,mw316),(1273,mw7),(1275,mw312),(1276,mw317)]
def wb38q : List (ℤ × Form) := [(mw308,RowTable.r2970.form),(mw307,RowTable.r2973.form),(mw308,RowTable.r2976.form),(mw288,RowTable.r2977.form),(mw307,RowTable.r2978.form),(mw308,RowTable.r2981.form),(mw309,RowTable.r2982.form),(mw310,RowTable.r2983.form),(mw311,RowTable.r2984.form),(mw7,RowTable.r2986.form),(mw312,RowTable.r2988.form),(mw313,RowTable.r2990.form),(mw314,RowTable.r2991.form),(mw315,RowTable.r2993.form),(mw316,RowTable.r2994.form),(mw7,RowTable.r2995.form),(mw312,RowTable.r2997.form),(mw317,RowTable.r2998.form)]
theorem wb38_scan_common : scanOk common rows.toList 0 wb38 wb38q = true := by decide +kernel
theorem wb38_valid_common : valid rows common wb38 = true := (scan_valid_pairs rows common wb38 wb38q wb38_scan_common).1
theorem wb38q_eq : pairs rows wb38 = wb38q := (scan_valid_pairs rows common wb38 wb38q wb38_scan_common).2
def wb39 : Weights := [(1280,mw318),(1281,mw319),(1283,mw320),(1284,mw321),(1285,mw317),(1289,mw318),(1290,mw319),(1292,mw320),(1293,mw321),(1294,mw322),(1297,mw323),(1298,mw324),(1301,mw325),(1306,mw326),(1307,mw327),(1309,mw328)]
def wb39q : List (ℤ × Form) := [(mw318,RowTable.r3002.form),(mw319,RowTable.r3003.form),(mw320,RowTable.r3005.form),(mw321,RowTable.r3006.form),(mw317,RowTable.r3007.form),(mw318,RowTable.r3011.form),(mw319,RowTable.r3012.form),(mw320,RowTable.r3014.form),(mw321,RowTable.r3015.form),(mw322,RowTable.r3016.form),(mw323,RowTable.r3019.form),(mw324,RowTable.r3020.form),(mw325,RowTable.r3023.form),(mw326,RowTable.r3028.form),(mw327,RowTable.r3029.form),(mw328,RowTable.r3031.form)]
theorem wb39_scan_common : scanOk common rows.toList 0 wb39 wb39q = true := by decide +kernel
theorem wb39_valid_common : valid rows common wb39 = true := (scan_valid_pairs rows common wb39 wb39q wb39_scan_common).1
theorem wb39q_eq : pairs rows wb39 = wb39q := (scan_valid_pairs rows common wb39 wb39q wb39_scan_common).2
def wb40 : Weights := [(1315,mw326),(1316,mw327),(1318,mw328),(1320,mw329),(1323,mw326),(1324,mw327),(1326,mw328),(1332,mw326),(1333,mw327),(1335,mw328),(1341,mw326),(1342,mw327)]
def wb40q : List (ℤ × Form) := [(mw326,RowTable.r3036.form),(mw327,RowTable.r3037.form),(mw328,RowTable.r3039.form),(mw329,RowTable.r3041.form),(mw326,RowTable.r3043.form),(mw327,RowTable.r636.form),(mw328,RowTable.r3045.form),(mw326,RowTable.r3050.form),(mw327,RowTable.r643.form),(mw328,RowTable.r3052.form),(mw326,RowTable.r3057.form),(mw327,RowTable.r650.form)]
theorem wb40_scan_common : scanOk common rows.toList 0 wb40 wb40q = true := by decide +kernel
theorem wb40_valid_common : valid rows common wb40 = true := (scan_valid_pairs rows common wb40 wb40q wb40_scan_common).1
theorem wb40q_eq : pairs rows wb40 = wb40q := (scan_valid_pairs rows common wb40 wb40q wb40_scan_common).2
def wb41 : Weights := [(1344,mw328),(1346,mw329),(1349,mw326),(1350,mw327),(1352,mw328),(1354,mw330),(1358,mw331),(1359,mw332),(1360,mw333),(1361,mw334),(1362,mw330),(1366,mw331),(1367,mw332),(1368,mw333),(1369,mw334),(1370,mw322),(1373,mw323),(1374,mw324)]
def wb41q : List (ℤ × Form) := [(mw328,RowTable.r3059.form),(mw329,RowTable.r3061.form),(mw326,RowTable.r3063.form),(mw327,RowTable.r657.form),(mw328,RowTable.r3065.form),(mw330,RowTable.r3067.form),(mw331,RowTable.r3070.form),(mw332,RowTable.r663.form),(mw333,RowTable.r3071.form),(mw334,RowTable.r3072.form),(mw330,RowTable.r3073.form),(mw331,RowTable.r3076.form),(mw332,RowTable.r669.form),(mw333,RowTable.r3077.form),(mw334,RowTable.r3078.form),(mw322,RowTable.r3079.form),(mw323,RowTable.r3081.form),(mw324,RowTable.r3082.form)]
theorem wb41_scan_common : scanOk common rows.toList 0 wb41 wb41q = true := by decide +kernel
theorem wb41_valid_common : valid rows common wb41 = true := (scan_valid_pairs rows common wb41 wb41q wb41_scan_common).1
theorem wb41q_eq : pairs rows wb41 = wb41q := (scan_valid_pairs rows common wb41 wb41q wb41_scan_common).2
def wb42 : Weights := [(1376,mw325),(1381,mw335),(1382,mw336),(1383,mw337),(1384,mw338),(1389,mw335),(1390,mw336),(1391,mw337),(1392,mw338),(1393,mw339),(1395,mw340),(1396,mw341),(1397,mw342),(1398,mw343),(1399,mw344),(1400,mw345),(1403,mw346),(1404,mw347),(1406,mw348),(1407,mw349)]
def wb42q : List (ℤ × Form) := [(mw325,RowTable.r3084.form),(mw335,RowTable.r3088.form),(mw336,RowTable.r3089.form),(mw337,RowTable.r3090.form),(mw338,RowTable.r3091.form),(mw335,RowTable.r3095.form),(mw336,RowTable.r3096.form),(mw337,RowTable.r3097.form),(mw338,RowTable.r3098.form),(mw339,RowTable.r3099.form),(mw340,RowTable.r3100.form),(mw341,RowTable.r3101.form),(mw342,RowTable.r3102.form),(mw343,RowTable.r3103.form),(mw344,RowTable.r3104.form),(mw345,RowTable.r3105.form),(mw346,RowTable.r3107.form),(mw347,RowTable.r3108.form),(mw348,RowTable.r3110.form),(mw349,RowTable.r3111.form)]
theorem wb42_scan_common : scanOk common rows.toList 0 wb42 wb42q = true := by decide +kernel
theorem wb42_valid_common : valid rows common wb42 = true := (scan_valid_pairs rows common wb42 wb42q wb42_scan_common).1
theorem wb42q_eq : pairs rows wb42 = wb42q := (scan_valid_pairs rows common wb42 wb42q wb42_scan_common).2
def wb43 : Weights := [(1408,mw345),(1411,mw346),(1412,mw347),(1414,mw348),(1415,mw349),(1416,mw350),(1418,mw351),(1419,mw352),(1420,mw353),(1421,mw354),(1423,mw345),(1425,mw7),(1429,mw355),(1431,mw356),(1432,mw345),(1434,mw7),(1438,mw355)]
def wb43q : List (ℤ × Form) := [(mw345,RowTable.r3112.form),(mw346,RowTable.r3114.form),(mw347,RowTable.r3115.form),(mw348,RowTable.r3117.form),(mw349,RowTable.r3118.form),(mw350,RowTable.r3119.form),(mw351,RowTable.r3120.form),(mw352,RowTable.r3121.form),(mw353,RowTable.r3122.form),(mw354,RowTable.r3123.form),(mw345,RowTable.r3125.form),(mw7,RowTable.r718.form),(mw355,RowTable.r3130.form),(mw356,RowTable.r3132.form),(mw345,RowTable.r3133.form),(mw7,RowTable.r725.form),(mw355,RowTable.r3138.form)]
theorem wb43_scan_common : scanOk common rows.toList 0 wb43 wb43q = true := by decide +kernel
theorem wb43_valid_common : valid rows common wb43 = true := (scan_valid_pairs rows common wb43 wb43q wb43_scan_common).1
theorem wb43q_eq : pairs rows wb43 = wb43q := (scan_valid_pairs rows common wb43 wb43q wb43_scan_common).2
def wb44 : Weights := [(1440,mw356),(1441,mw357),(1444,mw6),(1446,mw358),(1448,mw359),(1449,mw311),(1451,mw7),(1455,mw312),(1459,mw313),(1460,mw314),(1464,mw315),(1467,mw316),(1468,mw7)]
def wb44q : List (ℤ × Form) := [(mw356,RowTable.r3140.form),(mw357,RowTable.r3141.form),(mw6,RowTable.r3143.form),(mw358,RowTable.r3145.form),(mw359,RowTable.r3147.form),(mw311,RowTable.r3148.form),(mw7,RowTable.r739.form),(mw312,RowTable.r3153.form),(mw313,RowTable.r3156.form),(mw314,RowTable.r746.form),(mw315,RowTable.r3160.form),(mw316,RowTable.r3162.form),(mw7,RowTable.r3163.form)]
theorem wb44_scan_common : scanOk common rows.toList 0 wb44 wb44q = true := by decide +kernel
theorem wb44_valid_common : valid rows common wb44 = true := (scan_valid_pairs rows common wb44 wb44q wb44_scan_common).1
theorem wb44q_eq : pairs rows wb44 = wb44q := (scan_valid_pairs rows common wb44 wb44q wb44_scan_common).2
def wb45 : Weights := [(1472,mw312),(1475,mw311),(1477,mw7),(1481,mw312),(1485,mw313),(1486,mw314),(1490,mw315),(1493,mw316),(1494,mw7),(1498,mw312),(1502,mw360),(1503,mw361)]
def wb45q : List (ℤ × Form) := [(mw312,RowTable.r3167.form),(mw311,RowTable.r3169.form),(mw7,RowTable.r3171.form),(mw312,RowTable.r3175.form),(mw313,RowTable.r3179.form),(mw314,RowTable.r3180.form),(mw315,RowTable.r3184.form),(mw316,RowTable.r3187.form),(mw7,RowTable.r3188.form),(mw312,RowTable.r3192.form),(mw360,RowTable.r3196.form),(mw361,RowTable.r3197.form)]
theorem wb45_scan_common : scanOk common rows.toList 0 wb45 wb45q = true := by decide +kernel
theorem wb45_valid_common : valid rows common wb45 = true := (scan_valid_pairs rows common wb45 wb45q wb45_scan_common).1
theorem wb45q_eq : pairs rows wb45 = wb45q := (scan_valid_pairs rows common wb45 wb45q wb45_scan_common).2
def wb46 : Weights := [(1505,mw362),(1507,mw363),(1508,mw364),(1510,mw365),(1511,mw366),(1513,mw367),(1515,mw363),(1516,mw368),(1517,mw369),(1520,mw6),(1522,mw370),(1523,mw371),(1524,mw311),(1526,mw7),(1531,mw312),(1533,mw313),(1534,mw314)]
def wb46q : List (ℤ × Form) := [(mw362,RowTable.r3199.form),(mw363,RowTable.r3201.form),(mw364,RowTable.r3202.form),(mw365,RowTable.r3204.form),(mw366,RowTable.r3205.form),(mw367,RowTable.r3207.form),(mw363,RowTable.r3209.form),(mw368,RowTable.r3210.form),(mw369,RowTable.r3211.form),(mw6,RowTable.r3214.form),(mw370,RowTable.r3216.form),(mw371,RowTable.r3217.form),(mw311,RowTable.r3218.form),(mw7,RowTable.r3220.form),(mw312,RowTable.r3225.form),(mw313,RowTable.r3227.form),(mw314,RowTable.r3228.form)]
theorem wb46_scan_common : scanOk common rows.toList 0 wb46 wb46q = true := by decide +kernel
theorem wb46_valid_common : valid rows common wb46 = true := (scan_valid_pairs rows common wb46 wb46q wb46_scan_common).1
theorem wb46q_eq : pairs rows wb46 = wb46q := (scan_valid_pairs rows common wb46 wb46q wb46_scan_common).2
def wb47 : Weights := [(1539,mw315),(1540,mw316),(1541,mw7),(1546,mw312),(1547,mw311),(1550,mw372),(1551,mw373),(1553,mw374),(1556,mw375),(1559,mw376),(1561,mw377),(1563,mw316),(1565,mw372),(1566,mw373)]
def wb47q : List (ℤ × Form) := [(mw315,RowTable.r3233.form),(mw316,RowTable.r3234.form),(mw7,RowTable.r3235.form),(mw312,RowTable.r3240.form),(mw311,RowTable.r3241.form),(mw372,RowTable.r3244.form),(mw373,RowTable.r3245.form),(mw374,RowTable.r3247.form),(mw375,RowTable.r3250.form),(mw376,RowTable.r3253.form),(mw377,RowTable.r3255.form),(mw316,RowTable.r3257.form),(mw372,RowTable.r3259.form),(mw373,RowTable.r3260.form)]
theorem wb47_scan_common : scanOk common rows.toList 0 wb47 wb47q = true := by decide +kernel
theorem wb47_valid_common : valid rows common wb47 = true := (scan_valid_pairs rows common wb47 wb47q wb47_scan_common).1
theorem wb47q_eq : pairs rows wb47 = wb47q := (scan_valid_pairs rows common wb47 wb47q wb47_scan_common).2
def wb48 : Weights := [(1568,mw374),(1571,mw378),(1574,mw379),(1575,mw380),(1577,mw381),(1578,mw382),(1580,mw383),(1583,mw384),(1584,mw380),(1586,mw385),(1587,mw386),(1588,mw387),(1591,mw388),(1592,mw389),(1594,mw390),(1595,mw391),(1597,mw392)]
def wb48q : List (ℤ × Form) := [(mw374,RowTable.r3262.form),(mw378,RowTable.r3265.form),(mw379,RowTable.r3268.form),(mw380,RowTable.r3269.form),(mw381,RowTable.r3271.form),(mw382,RowTable.r3272.form),(mw383,RowTable.r3274.form),(mw384,RowTable.r3277.form),(mw380,RowTable.r3278.form),(mw385,RowTable.r3280.form),(mw386,RowTable.r3281.form),(mw387,RowTable.r3282.form),(mw388,RowTable.r3285.form),(mw389,RowTable.r3286.form),(mw390,RowTable.r3288.form),(mw391,RowTable.r3289.form),(mw392,RowTable.r3291.form)]
theorem wb48_scan_common : scanOk common rows.toList 0 wb48 wb48q = true := by decide +kernel
theorem wb48_valid_common : valid rows common wb48 = true := (scan_valid_pairs rows common wb48 wb48q wb48_scan_common).1
theorem wb48q_eq : pairs rows wb48 = wb48q := (scan_valid_pairs rows common wb48 wb48q wb48_scan_common).2
def wb49 : Weights := [(1600,mw393),(1601,mw394),(1602,mw395),(1604,mw396),(1606,mw397),(1609,mw398),(1610,mw399),(1611,mw400),(1613,mw401),(1614,mw402),(1617,mw403),(1618,mw404),(1619,mw405),(1621,mw406),(1623,mw378),(1626,mw379),(1627,mw380),(1628,mw407),(1629,mw408)]
def wb49q : List (ℤ × Form) := [(mw393,RowTable.r3294.form),(mw394,RowTable.r3295.form),(mw395,RowTable.r3296.form),(mw396,RowTable.r3298.form),(mw397,RowTable.r3300.form),(mw398,RowTable.r3303.form),(mw399,RowTable.r3304.form),(mw400,RowTable.r3305.form),(mw401,RowTable.r3307.form),(mw402,RowTable.r3308.form),(mw403,RowTable.r3311.form),(mw404,RowTable.r3312.form),(mw405,RowTable.r3313.form),(mw406,RowTable.r3315.form),(mw378,RowTable.r3317.form),(mw379,RowTable.r3320.form),(mw380,RowTable.r3321.form),(mw407,RowTable.r3322.form),(mw408,RowTable.r3323.form)]
theorem wb49_scan_common : scanOk common rows.toList 0 wb49 wb49q = true := by decide +kernel
theorem wb49_valid_common : valid rows common wb49 = true := (scan_valid_pairs rows common wb49 wb49q wb49_scan_common).1
theorem wb49q_eq : pairs rows wb49 = wb49q := (scan_valid_pairs rows common wb49 wb49q wb49_scan_common).2
def wb50 : Weights := [(1632,mw383),(1635,mw384),(1636,mw380),(1637,mw409),(1638,mw410),(1640,mw387),(1643,mw388),(1644,mw389),(1645,mw411),(1646,mw412),(1648,mw288),(1649,mw413),(1652,mw414),(1653,mw415),(1656,mw416),(1657,mw417),(1658,mw418),(1661,mw419),(1662,mw420)]
def wb50q : List (ℤ × Form) := [(mw383,RowTable.r3326.form),(mw384,RowTable.r3329.form),(mw380,RowTable.r3330.form),(mw409,RowTable.r3331.form),(mw410,RowTable.r3332.form),(mw387,RowTable.r3334.form),(mw388,RowTable.r3337.form),(mw389,RowTable.r3338.form),(mw411,RowTable.r3339.form),(mw412,RowTable.r3340.form),(mw288,RowTable.r3342.form),(mw413,RowTable.r3343.form),(mw414,RowTable.r3346.form),(mw415,RowTable.r3347.form),(mw416,RowTable.r3350.form),(mw417,RowTable.r3351.form),(mw418,RowTable.r3352.form),(mw419,RowTable.r3355.form),(mw420,RowTable.r3356.form)]
theorem wb50_scan_common : scanOk common rows.toList 0 wb50 wb50q = true := by decide +kernel
theorem wb50_valid_common : valid rows common wb50 = true := (scan_valid_pairs rows common wb50 wb50q wb50_scan_common).1
theorem wb50q_eq : pairs rows wb50 = wb50q := (scan_valid_pairs rows common wb50 wb50q wb50_scan_common).2
def wb51 : Weights := [(1665,mw421),(1666,mw288),(1668,mw422),(1669,mw423),(1670,mw424),(1673,mw425),(1674,mw426),(1677,mw427),(1678,mw428),(1681,mw429),(1682,mw430),(1684,mw365),(1686,mw431),(1687,mw432),(1690,mw433),(1691,mw434),(1692,mw435),(1694,mw436),(1695,mw437)]
def wb51q : List (ℤ × Form) := [(mw421,RowTable.r3359.form),(mw288,RowTable.r3360.form),(mw422,RowTable.r3362.form),(mw423,RowTable.r3363.form),(mw424,RowTable.r3364.form),(mw425,RowTable.r3367.form),(mw426,RowTable.r3368.form),(mw427,RowTable.r3371.form),(mw428,RowTable.r3372.form),(mw429,RowTable.r3375.form),(mw430,RowTable.r3376.form),(mw365,RowTable.r3378.form),(mw431,RowTable.r3380.form),(mw432,RowTable.r3381.form),(mw433,RowTable.r3384.form),(mw434,RowTable.r3385.form),(mw435,RowTable.r3386.form),(mw436,RowTable.r3388.form),(mw437,RowTable.r3389.form)]
theorem wb51_scan_common : scanOk common rows.toList 0 wb51 wb51q = true := by decide +kernel
theorem wb51_valid_common : valid rows common wb51 = true := (scan_valid_pairs rows common wb51 wb51q wb51_scan_common).1
theorem wb51q_eq : pairs rows wb51 = wb51q := (scan_valid_pairs rows common wb51 wb51q wb51_scan_common).2
def wb52 : Weights := [(1698,mw438),(1699,mw439),(1700,mw345),(1703,mw346),(1704,mw347),(1705,mw440),(1708,mw441),(1709,mw345),(1712,mw346),(1713,mw347),(1714,mw440),(1717,mw441),(1718,mw442),(1720,mw443),(1721,mw444),(1722,mw445),(1724,mw446),(1727,mw447)]
def wb52q : List (ℤ × Form) := [(mw438,RowTable.r3392.form),(mw439,RowTable.r3393.form),(mw345,RowTable.r3394.form),(mw346,RowTable.r3397.form),(mw347,RowTable.r3398.form),(mw440,RowTable.r3399.form),(mw441,RowTable.r3402.form),(mw345,RowTable.r3403.form),(mw346,RowTable.r3406.form),(mw347,RowTable.r3407.form),(mw440,RowTable.r3408.form),(mw441,RowTable.r3411.form),(mw442,RowTable.r3412.form),(mw443,RowTable.r3414.form),(mw444,RowTable.r3415.form),(mw445,RowTable.r3416.form),(mw446,RowTable.r3418.form),(mw447,RowTable.r3421.form)]
theorem wb52_scan_common : scanOk common rows.toList 0 wb52 wb52q = true := by decide +kernel
theorem wb52_valid_common : valid rows common wb52 = true := (scan_valid_pairs rows common wb52 wb52q wb52_scan_common).1
theorem wb52q_eq : pairs rows wb52 = wb52q := (scan_valid_pairs rows common wb52 wb52q wb52_scan_common).2
def wb53 : Weights := [(1731,mw7),(1733,mw312),(1736,mw7),(1738,mw312),(1739,mw448),(1740,mw7),(1742,mw312),(1743,mw449),(1747,mw450),(1748,mw451),(1750,mw452),(1751,mw453),(1752,mw449),(1756,mw450),(1757,mw451),(1759,mw452)]
def wb53q : List (ℤ × Form) := [(mw7,RowTable.r3425.form),(mw312,RowTable.r3427.form),(mw7,RowTable.r3430.form),(mw312,RowTable.r3432.form),(mw448,RowTable.r3433.form),(mw7,RowTable.r3434.form),(mw312,RowTable.r3436.form),(mw449,RowTable.r3437.form),(mw450,RowTable.r3441.form),(mw451,RowTable.r3442.form),(mw452,RowTable.r3444.form),(mw453,RowTable.r3445.form),(mw449,RowTable.r3446.form),(mw450,RowTable.r3450.form),(mw451,RowTable.r3451.form),(mw452,RowTable.r3453.form)]
theorem wb53_scan_common : scanOk common rows.toList 0 wb53 wb53q = true := by decide +kernel
theorem wb53_valid_common : valid rows common wb53 = true := (scan_valid_pairs rows common wb53 wb53q wb53_scan_common).1
theorem wb53q_eq : pairs rows wb53 = wb53q := (scan_valid_pairs rows common wb53 wb53q wb53_scan_common).2
def wb54 : Weights := [(1760,mw453),(1761,mw454),(1762,mw455),(1765,mw456),(1766,mw457),(1767,mw458),(1768,mw459),(1773,mw326),(1774,mw327),(1776,mw328),(1782,mw326),(1783,mw327),(1785,mw328),(1787,mw460),(1788,mw461),(1790,mw462),(1791,mw327)]
def wb54q : List (ℤ × Form) := [(mw453,RowTable.r3454.form),(mw454,RowTable.r3455.form),(mw455,RowTable.r3456.form),(mw456,RowTable.r3459.form),(mw457,RowTable.r3460.form),(mw458,RowTable.r3461.form),(mw459,RowTable.r3462.form),(mw326,RowTable.r3467.form),(mw327,RowTable.r3468.form),(mw328,RowTable.r3470.form),(mw326,RowTable.r3476.form),(mw327,RowTable.r3477.form),(mw328,RowTable.r3479.form),(mw460,RowTable.r3481.form),(mw461,RowTable.r3482.form),(mw462,RowTable.r3484.form),(mw327,RowTable.r3485.form)]
theorem wb54_scan_common : scanOk common rows.toList 0 wb54 wb54q = true := by decide +kernel
theorem wb54_valid_common : valid rows common wb54 = true := (scan_valid_pairs rows common wb54 wb54q wb54_scan_common).1
theorem wb54q_eq : pairs rows wb54 = wb54q := (scan_valid_pairs rows common wb54 wb54q wb54_scan_common).2
def wb55 : Weights := [(1793,mw1),(1799,mw326),(1800,mw327),(1802,mw328),(1808,mw326),(1809,mw327),(1811,mw328),(1813,mw460),(1814,mw461),(1816,mw462),(1817,mw327),(1819,mw1),(1821,mw463)]
def wb55q : List (ℤ × Form) := [(mw1,RowTable.r3487.form),(mw326,RowTable.r3493.form),(mw327,RowTable.r3494.form),(mw328,RowTable.r3496.form),(mw326,RowTable.r3502.form),(mw327,RowTable.r3503.form),(mw328,RowTable.r3505.form),(mw460,RowTable.r3507.form),(mw461,RowTable.r3508.form),(mw462,RowTable.r3510.form),(mw327,RowTable.r3511.form),(mw1,RowTable.r3513.form),(mw463,RowTable.r3515.form)]
theorem wb55_scan_common : scanOk common rows.toList 0 wb55 wb55q = true := by decide +kernel
theorem wb55_valid_common : valid rows common wb55 = true := (scan_valid_pairs rows common wb55 wb55q wb55_scan_common).1
theorem wb55q_eq : pairs rows wb55 = wb55q := (scan_valid_pairs rows common wb55 wb55q wb55_scan_common).2
def wb56 : Weights := [(1825,mw464),(1826,mw465),(1827,mw466),(1828,mw467),(1829,mw463),(1833,mw464),(1834,mw465),(1835,mw466),(1836,mw467),(1837,mw468),(1838,mw469),(1840,mw470),(1841,mw471),(1843,mw472),(1848,mw335),(1849,mw336),(1850,mw337),(1851,mw338)]
def wb56q : List (ℤ × Form) := [(mw464,RowTable.r3518.form),(mw465,RowTable.r3519.form),(mw466,RowTable.r3520.form),(mw467,RowTable.r3521.form),(mw463,RowTable.r3522.form),(mw464,RowTable.r1447.form),(mw465,RowTable.r3524.form),(mw466,RowTable.r3525.form),(mw467,RowTable.r3526.form),(mw468,RowTable.r3527.form),(mw469,RowTable.r1452.form),(mw470,RowTable.r1454.form),(mw471,RowTable.r3528.form),(mw472,RowTable.r3530.form),(mw335,RowTable.r1461.form),(mw336,RowTable.r3533.form),(mw337,RowTable.r3534.form),(mw338,RowTable.r1462.form)]
theorem wb56_scan_common : scanOk common rows.toList 0 wb56 wb56q = true := by decide +kernel
theorem wb56_valid_common : valid rows common wb56 = true := (scan_valid_pairs rows common wb56 wb56q wb56_scan_common).1
theorem wb56q_eq : pairs rows wb56 = wb56q := (scan_valid_pairs rows common wb56 wb56q wb56_scan_common).2
def wb57 : Weights := [(1856,mw335),(1857,mw336),(1858,mw337),(1859,mw338),(1860,mw473),(1862,mw474),(1863,mw475),(1864,mw476),(1865,mw477),(1866,mw478),(1867,mw479),(1870,mw480),(1871,mw481),(1873,mw482),(1874,mw483),(1875,mw479),(1878,mw480),(1879,mw481),(1881,mw482),(1882,mw483),(1883,mw484),(1885,mw485),(1886,mw486),(1887,mw487)]
def wb57q : List (ℤ × Form) := [(mw335,RowTable.r3538.form),(mw336,RowTable.r3539.form),(mw337,RowTable.r3540.form),(mw338,RowTable.r1468.form),(mw473,RowTable.r3541.form),(mw474,RowTable.r1473.form),(mw475,RowTable.r1474.form),(mw476,RowTable.r3542.form),(mw477,RowTable.r3543.form),(mw478,RowTable.r3544.form),(mw479,RowTable.r3545.form),(mw480,RowTable.r1480.form),(mw481,RowTable.r1481.form),(mw482,RowTable.r3548.form),(mw483,RowTable.r3549.form),(mw479,RowTable.r3550.form),(mw480,RowTable.r1487.form),(mw481,RowTable.r1488.form),(mw482,RowTable.r3553.form),(mw483,RowTable.r3554.form),(mw484,RowTable.r3555.form),(mw485,RowTable.r3556.form),(mw486,RowTable.r3557.form),(mw487,RowTable.r3558.form)]
theorem wb57_scan_common : scanOk common rows.toList 0 wb57 wb57q = true := by decide +kernel
theorem wb57_valid_common : valid rows common wb57 = true := (scan_valid_pairs rows common wb57 wb57q wb57_scan_common).1
theorem wb57q_eq : pairs rows wb57 = wb57q := (scan_valid_pairs rows common wb57 wb57q wb57_scan_common).2
def wb58 : Weights := [(1888,mw488),(1890,mw489),(1892,mw7),(1896,mw490),(1898,mw491),(1899,mw489),(1901,mw7),(1905,mw490),(1907,mw491),(1908,mw492),(1909,mw7),(1913,mw493),(1915,mw494)]
def wb58q : List (ℤ × Form) := [(mw488,RowTable.r3559.form),(mw489,RowTable.r3561.form),(mw7,RowTable.r1497.form),(mw490,RowTable.r3564.form),(mw491,RowTable.r3566.form),(mw489,RowTable.r3567.form),(mw7,RowTable.r1503.form),(mw490,RowTable.r3570.form),(mw491,RowTable.r3572.form),(mw492,RowTable.r3573.form),(mw7,RowTable.r1509.form),(mw493,RowTable.r1512.form),(mw494,RowTable.r3576.form)]
theorem wb58_scan_common : scanOk common rows.toList 0 wb58 wb58q = true := by decide +kernel
theorem wb58_valid_common : valid rows common wb58 = true := (scan_valid_pairs rows common wb58 wb58q wb58_scan_common).1
theorem wb58q_eq : pairs rows wb58 = wb58q := (scan_valid_pairs rows common wb58 wb58q wb58_scan_common).2
def wb59 : Weights := [(1920,mw6),(1922,mw312),(1929,mw6),(1931,mw312),(1934,mw448),(1935,mw7),(1939,mw312),(1946,mw6),(1948,mw372),(1950,mw495)]
def wb59q : List (ℤ × Form) := [(mw6,RowTable.r3581.form),(mw312,RowTable.r3583.form),(mw6,RowTable.r3589.form),(mw312,RowTable.r3591.form),(mw448,RowTable.r3593.form),(mw7,RowTable.r3594.form),(mw312,RowTable.r3598.form),(mw6,RowTable.r3604.form),(mw372,RowTable.r3606.form),(mw495,RowTable.r3608.form)]
theorem wb59_scan_common : scanOk common rows.toList 0 wb59 wb59q = true := by decide +kernel
theorem wb59_valid_common : valid rows common wb59 = true := (scan_valid_pairs rows common wb59 wb59q wb59_scan_common).1
theorem wb59q_eq : pairs rows wb59 = wb59q := (scan_valid_pairs rows common wb59 wb59q wb59_scan_common).2
def wb60 : Weights := [(1984,mw504),(1985,mw7),(1989,mw505),(1990,mw506),(1995,mw6),(1997,mw507),(1998,mw372),(2003,mw6),(2005,mw507),(2006,mw372),(2007,mw448),(2008,mw7),(2013,mw312),(2014,mw508)]
def wb60q : List (ℤ × Form) := [(mw504,RowTable.r3642.form),(mw7,RowTable.r3643.form),(mw505,RowTable.r3647.form),(mw506,RowTable.r3648.form),(mw6,RowTable.r3653.form),(mw507,RowTable.r3655.form),(mw372,RowTable.r3656.form),(mw6,RowTable.r3661.form),(mw507,RowTable.r3663.form),(mw372,RowTable.r3664.form),(mw448,RowTable.r3665.form),(mw7,RowTable.r3666.form),(mw312,RowTable.r3671.form),(mw508,RowTable.r3672.form)]
theorem wb60_scan_common : scanOk common rows.toList 0 wb60 wb60q = true := by decide +kernel
theorem wb60_valid_common : valid rows common wb60 = true := (scan_valid_pairs rows common wb60 wb60q wb60_scan_common).1
theorem wb60q_eq : pairs rows wb60 = wb60q := (scan_valid_pairs rows common wb60 wb60q wb60_scan_common).2
def wb61 : Weights := [(2017,mw372),(2018,mw373),(2020,mw374),(2023,mw509),(2025,mw510),(2026,mw511),(2028,mw512),(2030,mw513),(2032,mw372),(2033,mw373),(2035,mw374),(2037,mw514),(2041,mw515),(2042,mw516),(2044,mw517),(2045,mw518),(2046,mw514)]
def wb61q : List (ℤ × Form) := [(mw372,RowTable.r3675.form),(mw373,RowTable.r3676.form),(mw374,RowTable.r3678.form),(mw509,RowTable.r3681.form),(mw510,RowTable.r3683.form),(mw511,RowTable.r3684.form),(mw512,RowTable.r3686.form),(mw513,RowTable.r3688.form),(mw372,RowTable.r3690.form),(mw373,RowTable.r3691.form),(mw374,RowTable.r3693.form),(mw514,RowTable.r3695.form),(mw515,RowTable.r3699.form),(mw516,RowTable.r3700.form),(mw517,RowTable.r3702.form),(mw518,RowTable.r3703.form),(mw514,RowTable.r3704.form)]
theorem wb61_scan_common : scanOk common rows.toList 0 wb61 wb61q = true := by decide +kernel
theorem wb61_valid_common : valid rows common wb61 = true := (scan_valid_pairs rows common wb61 wb61q wb61_scan_common).1
theorem wb61q_eq : pairs rows wb61 = wb61q := (scan_valid_pairs rows common wb61 wb61q wb61_scan_common).2
def wb62 : Weights := [(2050,mw515),(2051,mw516),(2053,mw517),(2054,mw518),(2055,mw519),(2056,mw520),(2058,mw521),(2059,mw522),(2061,mw523),(2062,mw524),(2063,mw525),(2067,mw403),(2068,mw404),(2069,mw526),(2071,mw527),(2072,mw525),(2076,mw403),(2077,mw404),(2078,mw526)]
def wb62q : List (ℤ × Form) := [(mw515,RowTable.r3708.form),(mw516,RowTable.r3709.form),(mw517,RowTable.r3711.form),(mw518,RowTable.r3712.form),(mw519,RowTable.r3713.form),(mw520,RowTable.r3714.form),(mw521,RowTable.r3716.form),(mw522,RowTable.r3717.form),(mw523,RowTable.r3719.form),(mw524,RowTable.r3720.form),(mw525,RowTable.r3721.form),(mw403,RowTable.r3725.form),(mw404,RowTable.r3726.form),(mw526,RowTable.r3727.form),(mw527,RowTable.r3729.form),(mw525,RowTable.r3730.form),(mw403,RowTable.r3734.form),(mw404,RowTable.r3735.form),(mw526,RowTable.r3736.form)]
theorem wb62_scan_common : scanOk common rows.toList 0 wb62 wb62q = true := by decide +kernel
theorem wb62_valid_common : valid rows common wb62 = true := (scan_valid_pairs rows common wb62 wb62q wb62_scan_common).1
theorem wb62q_eq : pairs rows wb62 = wb62q := (scan_valid_pairs rows common wb62 wb62q wb62_scan_common).2
def wb63 : Weights := [(2080,mw527),(2081,mw528),(2082,mw455),(2085,mw529),(2086,mw530),(2087,mw1),(2088,mw531),(2089,mw532),(2093,mw6),(2095,mw533),(2096,mw534),(2097,mw535),(2098,mw532),(2102,mw6),(2104,mw533),(2105,mw534),(2106,mw535),(2107,mw528),(2108,mw455),(2111,mw529)]
def wb63q : List (ℤ × Form) := [(mw527,RowTable.r3738.form),(mw528,RowTable.r3739.form),(mw455,RowTable.r3740.form),(mw529,RowTable.r3743.form),(mw530,RowTable.r3744.form),(mw1,RowTable.r3745.form),(mw531,RowTable.r3746.form),(mw532,RowTable.r3747.form),(mw6,RowTable.r3751.form),(mw533,RowTable.r3753.form),(mw534,RowTable.r3754.form),(mw535,RowTable.r3755.form),(mw532,RowTable.r3756.form),(mw6,RowTable.r3760.form),(mw533,RowTable.r3762.form),(mw534,RowTable.r3763.form),(mw535,RowTable.r3764.form),(mw528,RowTable.r3765.form),(mw455,RowTable.r3766.form),(mw529,RowTable.r3769.form)]
theorem wb63_scan_common : scanOk common rows.toList 0 wb63 wb63q = true := by decide +kernel
theorem wb63_valid_common : valid rows common wb63 = true := (scan_valid_pairs rows common wb63 wb63q wb63_scan_common).1
theorem wb63q_eq : pairs rows wb63 = wb63q := (scan_valid_pairs rows common wb63 wb63q wb63_scan_common).2
def wb64 : Weights := [(2112,mw530),(2113,mw536),(2114,mw537),(2115,mw288),(2116,mw538),(2119,mw539),(2120,mw415),(2123,mw540),(2124,mw541),(2125,mw542),(2128,mw543),(2129,mw544),(2132,mw545),(2133,mw546),(2134,mw547),(2136,mw548),(2137,mw549),(2140,mw550)]
def wb64q : List (ℤ × Form) := [(mw530,RowTable.r3770.form),(mw536,RowTable.r3771.form),(mw537,RowTable.r3772.form),(mw288,RowTable.r3773.form),(mw538,RowTable.r3774.form),(mw539,RowTable.r3777.form),(mw415,RowTable.r3778.form),(mw540,RowTable.r3781.form),(mw541,RowTable.r3782.form),(mw542,RowTable.r3783.form),(mw543,RowTable.r3786.form),(mw544,RowTable.r3787.form),(mw545,RowTable.r3790.form),(mw546,RowTable.r3791.form),(mw547,RowTable.r3792.form),(mw548,RowTable.r3794.form),(mw549,RowTable.r3795.form),(mw550,RowTable.r3798.form)]
theorem wb64_scan_common : scanOk common rows.toList 0 wb64 wb64q = true := by decide +kernel
theorem wb64_valid_common : valid rows common wb64 = true := (scan_valid_pairs rows common wb64 wb64q wb64_scan_common).1
theorem wb64q_eq : pairs rows wb64 = wb64q := (scan_valid_pairs rows common wb64 wb64q wb64_scan_common).2
def wb65 : Weights := [(2144,mw551),(2145,mw552),(2148,mw553),(2149,mw554),(2153,mw551),(2154,mw552),(2157,mw553),(2158,mw554),(2159,mw555),(2161,mw556),(2162,mw557),(2165,mw558),(2166,mw559),(2167,mw479),(2170,mw480),(2171,mw481),(2172,mw560),(2175,mw561)]
def wb65q : List (ℤ × Form) := [(mw551,RowTable.r3802.form),(mw552,RowTable.r3803.form),(mw553,RowTable.r3806.form),(mw554,RowTable.r3807.form),(mw551,RowTable.r3811.form),(mw552,RowTable.r3812.form),(mw553,RowTable.r3815.form),(mw554,RowTable.r3816.form),(mw555,RowTable.r3817.form),(mw556,RowTable.r3819.form),(mw557,RowTable.r3820.form),(mw558,RowTable.r3823.form),(mw559,RowTable.r3824.form),(mw479,RowTable.r3825.form),(mw480,RowTable.r3828.form),(mw481,RowTable.r3829.form),(mw560,RowTable.r3830.form),(mw561,RowTable.r3833.form)]
theorem wb65_scan_common : scanOk common rows.toList 0 wb65 wb65q = true := by decide +kernel
theorem wb65_valid_common : valid rows common wb65 = true := (scan_valid_pairs rows common wb65 wb65q wb65_scan_common).1
theorem wb65q_eq : pairs rows wb65 = wb65q := (scan_valid_pairs rows common wb65 wb65q wb65_scan_common).2
def wb66 : Weights := [(2176,mw479),(2179,mw480),(2180,mw481),(2181,mw560),(2184,mw561),(2185,mw562),(2187,mw563),(2188,mw564),(2189,mw565),(2191,mw566),(2194,mw447),(2198,mw7),(2200,mw312),(2203,mw7),(2205,mw312),(2206,mw567),(2207,mw7)]
def wb66q : List (ℤ × Form) := [(mw479,RowTable.r3834.form),(mw480,RowTable.r3837.form),(mw481,RowTable.r3838.form),(mw560,RowTable.r3839.form),(mw561,RowTable.r3842.form),(mw562,RowTable.r3843.form),(mw563,RowTable.r3845.form),(mw564,RowTable.r3846.form),(mw565,RowTable.r3847.form),(mw566,RowTable.r3849.form),(mw447,RowTable.r3852.form),(mw7,RowTable.r3856.form),(mw312,RowTable.r3858.form),(mw7,RowTable.r3861.form),(mw312,RowTable.r3863.form),(mw567,RowTable.r3864.form),(mw7,RowTable.r3865.form)]
theorem wb66_scan_common : scanOk common rows.toList 0 wb66 wb66q = true := by decide +kernel
theorem wb66_valid_common : valid rows common wb66 = true := (scan_valid_pairs rows common wb66 wb66q wb66_scan_common).1
theorem wb66q_eq : pairs rows wb66 = wb66q := (scan_valid_pairs rows common wb66 wb66q wb66_scan_common).2
def wb67 : Weights := [(2209,mw312),(2210,mw568),(2212,mw569),(2214,mw570),(2215,mw571),(2218,mw1),(2219,mw568),(2221,mw569),(2223,mw570),(2224,mw571),(2227,mw1),(2228,mw572),(2229,mw573),(2231,mw574),(2232,mw575),(2235,mw576)]
def wb67q : List (ℤ × Form) := [(mw312,RowTable.r3867.form),(mw568,RowTable.r3868.form),(mw569,RowTable.r3870.form),(mw570,RowTable.r3872.form),(mw571,RowTable.r3873.form),(mw1,RowTable.r3876.form),(mw568,RowTable.r3877.form),(mw569,RowTable.r3879.form),(mw570,RowTable.r3881.form),(mw571,RowTable.r3882.form),(mw1,RowTable.r3885.form),(mw572,RowTable.r3886.form),(mw573,RowTable.r3887.form),(mw574,RowTable.r3889.form),(mw575,RowTable.r3890.form),(mw576,RowTable.r3893.form)]
theorem wb67_scan_common : scanOk common rows.toList 0 wb67 wb67q = true := by decide +kernel
theorem wb67_valid_common : valid rows common wb67 = true := (scan_valid_pairs rows common wb67 wb67q wb67_scan_common).1
theorem wb67q_eq : pairs rows wb67 = wb67q := (scan_valid_pairs rows common wb67 wb67q wb67_scan_common).2
def wb68 : Weights := [(2240,mw326),(2241,mw327),(2243,mw328),(2249,mw326),(2250,mw327),(2252,mw328),(2254,mw577),(2257,mw326),(2258,mw327),(2260,mw328),(2266,mw326),(2267,mw327),(2269,mw328)]
def wb68q : List (ℤ × Form) := [(mw326,RowTable.r3898.form),(mw327,RowTable.r3899.form),(mw328,RowTable.r3901.form),(mw326,RowTable.r3907.form),(mw327,RowTable.r3908.form),(mw328,RowTable.r3910.form),(mw577,RowTable.r3912.form),(mw326,RowTable.r3915.form),(mw327,RowTable.r3916.form),(mw328,RowTable.r3918.form),(mw326,RowTable.r3924.form),(mw327,RowTable.r3925.form),(mw328,RowTable.r3927.form)]
theorem wb68_scan_common : scanOk common rows.toList 0 wb68 wb68q = true := by decide +kernel
theorem wb68_valid_common : valid rows common wb68 = true := (scan_valid_pairs rows common wb68 wb68q wb68_scan_common).1
theorem wb68q_eq : pairs rows wb68 = wb68q := (scan_valid_pairs rows common wb68 wb68q wb68_scan_common).2
def wb69 : Weights := [(2275,mw326),(2276,mw327),(2278,mw328),(2280,mw577),(2283,mw326),(2284,mw327),(2286,mw328),(2288,mw568),(2290,mw569),(2292,mw570),(2293,mw571),(2295,mw1),(2296,mw568),(2298,mw569),(2300,mw570),(2301,mw571),(2303,mw1)]
def wb69q : List (ℤ × Form) := [(mw326,RowTable.r3933.form),(mw327,RowTable.r3934.form),(mw328,RowTable.r3936.form),(mw577,RowTable.r3938.form),(mw326,RowTable.r3941.form),(mw327,RowTable.r3942.form),(mw328,RowTable.r3944.form),(mw568,RowTable.r3946.form),(mw569,RowTable.r3948.form),(mw570,RowTable.r3950.form),(mw571,RowTable.r3951.form),(mw1,RowTable.r3953.form),(mw568,RowTable.r3954.form),(mw569,RowTable.r3956.form),(mw570,RowTable.r3958.form),(mw571,RowTable.r3959.form),(mw1,RowTable.r3961.form)]
theorem wb69_scan_common : scanOk common rows.toList 0 wb69 wb69q = true := by decide +kernel
theorem wb69_valid_common : valid rows common wb69 = true := (scan_valid_pairs rows common wb69 wb69q wb69_scan_common).1
theorem wb69q_eq : pairs rows wb69 = wb69q := (scan_valid_pairs rows common wb69 wb69q wb69_scan_common).2
def wb70 : Weights := [(2304,mw572),(2305,mw573),(2307,mw574),(2308,mw575),(2310,mw576),(2315,mw335),(2316,mw336),(2317,mw337),(2318,mw338),(2323,mw335),(2324,mw336),(2325,mw337),(2326,mw338),(2327,mw578),(2329,mw579),(2330,mw580),(2331,mw581),(2332,mw582),(2334,mw288)]
def wb70q : List (ℤ × Form) := [(mw572,RowTable.r3962.form),(mw573,RowTable.r3963.form),(mw574,RowTable.r3965.form),(mw575,RowTable.r3966.form),(mw576,RowTable.r3968.form),(mw335,RowTable.r3973.form),(mw336,RowTable.r3974.form),(mw337,RowTable.r3975.form),(mw338,RowTable.r3976.form),(mw335,RowTable.r3981.form),(mw336,RowTable.r3982.form),(mw337,RowTable.r3983.form),(mw338,RowTable.r3984.form),(mw578,RowTable.r3985.form),(mw579,RowTable.r3987.form),(mw580,RowTable.r3988.form),(mw581,RowTable.r3989.form),(mw582,RowTable.r3990.form),(mw288,RowTable.r3992.form)]
theorem wb70_scan_common : scanOk common rows.toList 0 wb70 wb70q = true := by decide +kernel
theorem wb70_valid_common : valid rows common wb70 = true := (scan_valid_pairs rows common wb70 wb70q wb70_scan_common).1
theorem wb70q_eq : pairs rows wb70 = wb70q := (scan_valid_pairs rows common wb70 wb70q wb70_scan_common).2
def wb71 : Weights := [(2337,mw583),(2338,mw423),(2340,mw584),(2341,mw584),(2342,mw288),(2345,mw583),(2346,mw423),(2348,mw584),(2349,mw584),(2350,mw578),(2352,mw579),(2353,mw580),(2354,mw581),(2355,mw582),(2357,mw585),(2359,mw7),(2363,mw586),(2365,mw587),(2366,mw585)]
def wb71q : List (ℤ × Form) := [(mw583,RowTable.r3995.form),(mw423,RowTable.r3996.form),(mw584,RowTable.r3998.form),(mw584,RowTable.r3999.form),(mw288,RowTable.r4000.form),(mw583,RowTable.r4003.form),(mw423,RowTable.r4004.form),(mw584,RowTable.r4006.form),(mw584,RowTable.r4007.form),(mw578,RowTable.r4008.form),(mw579,RowTable.r4010.form),(mw580,RowTable.r4011.form),(mw581,RowTable.r4012.form),(mw582,RowTable.r4013.form),(mw585,RowTable.r4015.form),(mw7,RowTable.r4017.form),(mw586,RowTable.r4021.form),(mw587,RowTable.r4023.form),(mw585,RowTable.r4024.form)]
theorem wb71_scan_common : scanOk common rows.toList 0 wb71 wb71q = true := by decide +kernel
theorem wb71_valid_common : valid rows common wb71 = true := (scan_valid_pairs rows common wb71 wb71q wb71_scan_common).1
theorem wb71q_eq : pairs rows wb71 = wb71q := (scan_valid_pairs rows common wb71 wb71q wb71_scan_common).2
def wb72 : Weights := [(2368,mw7),(2372,mw586),(2374,mw587),(2375,mw588),(2376,mw7),(2380,mw589),(2382,mw590),(2385,mw7),(2389,mw312),(2394,mw7),(2398,mw312)]
def wb72q : List (ℤ × Form) := [(mw7,RowTable.r4026.form),(mw586,RowTable.r4030.form),(mw587,RowTable.r4032.form),(mw588,RowTable.r4033.form),(mw7,RowTable.r4034.form),(mw589,RowTable.r4038.form),(mw590,RowTable.r4040.form),(mw7,RowTable.r4043.form),(mw312,RowTable.r4047.form),(mw7,RowTable.r4051.form),(mw312,RowTable.r4055.form)]
theorem wb72_scan_common : scanOk common rows.toList 0 wb72 wb72q = true := by decide +kernel
theorem wb72_valid_common : valid rows common wb72 = true := (scan_valid_pairs rows common wb72 wb72q wb72_scan_common).1
theorem wb72q_eq : pairs rows wb72 = wb72q := (scan_valid_pairs rows common wb72 wb72q wb72_scan_common).2
def wb73 : Weights := [(2401,mw567),(2402,mw7),(2406,mw312),(2411,mw7),(2415,mw312),(2420,mw7),(2424,mw312),(2427,mw567),(2428,mw7)]
def wb73q : List (ℤ × Form) := [(mw567,RowTable.r4057.form),(mw7,RowTable.r4058.form),(mw312,RowTable.r4062.form),(mw7,RowTable.r4066.form),(mw312,RowTable.r4070.form),(mw7,RowTable.r4075.form),(mw312,RowTable.r4079.form),(mw567,RowTable.r4082.form),(mw7,RowTable.r4083.form)]
theorem wb73_scan_common : scanOk common rows.toList 0 wb73 wb73q = true := by decide +kernel
theorem wb73_valid_common : valid rows common wb73 = true := (scan_valid_pairs rows common wb73 wb73q wb73_scan_common).1
theorem wb73q_eq : pairs rows wb73 = wb73q := (scan_valid_pairs rows common wb73 wb73q wb73_scan_common).2
def wb74 : Weights := [(2432,mw312),(2435,mw591),(2437,mw592),(2441,mw593),(2442,mw593),(2443,mw591),(2445,mw592),(2449,mw593),(2450,mw593),(2451,mw588),(2452,mw7),(2456,mw589),(2457,mw590),(2460,mw7)]
def wb74q : List (ℤ × Form) := [(mw312,RowTable.r4087.form),(mw591,RowTable.r4090.form),(mw592,RowTable.r4092.form),(mw593,RowTable.r4096.form),(mw593,RowTable.r4097.form),(mw591,RowTable.r4098.form),(mw592,RowTable.r4100.form),(mw593,RowTable.r4104.form),(mw593,RowTable.r4105.form),(mw588,RowTable.r4106.form),(mw7,RowTable.r4107.form),(mw589,RowTable.r4111.form),(mw590,RowTable.r4112.form),(mw7,RowTable.r4115.form)]
theorem wb74_scan_common : scanOk common rows.toList 0 wb74 wb74q = true := by decide +kernel
theorem wb74_valid_common : valid rows common wb74 = true := (scan_valid_pairs rows common wb74 wb74q wb74_scan_common).1
theorem wb74q_eq : pairs rows wb74 = wb74q := (scan_valid_pairs rows common wb74 wb74q wb74_scan_common).2
def wb75 : Weights := [(2465,mw312),(2468,mw7),(2473,mw312),(2474,mw567),(2475,mw7),(2480,mw312),(2484,mw372),(2485,mw373),(2487,mw374),(2492,mw372),(2493,mw373),(2495,mw374)]
def wb75q : List (ℤ × Form) := [(mw312,RowTable.r4120.form),(mw7,RowTable.r4123.form),(mw312,RowTable.r4128.form),(mw567,RowTable.r4129.form),(mw7,RowTable.r4130.form),(mw312,RowTable.r4135.form),(mw372,RowTable.r4139.form),(mw373,RowTable.r4140.form),(mw374,RowTable.r4142.form),(mw372,RowTable.r4147.form),(mw373,RowTable.r4148.form),(mw374,RowTable.r4150.form)]
theorem wb75_scan_common : scanOk common rows.toList 0 wb75 wb75q = true := by decide +kernel
theorem wb75_valid_common : valid rows common wb75 = true := (scan_valid_pairs rows common wb75 wb75q wb75_scan_common).1
theorem wb75q_eq : pairs rows wb75 = wb75q := (scan_valid_pairs rows common wb75 wb75q wb75_scan_common).2
def wb76 : Weights := [(2497,mw567),(2499,mw372),(2500,mw373),(2502,mw374),(2504,mw594),(2508,mw595),(2509,mw596),(2511,mw597),(2512,mw598),(2513,mw594),(2517,mw595),(2518,mw596),(2520,mw597),(2521,mw598),(2522,mw599),(2523,mw600),(2525,mw601),(2526,mw602)]
def wb76q : List (ℤ × Form) := [(mw567,RowTable.r4152.form),(mw372,RowTable.r4154.form),(mw373,RowTable.r4155.form),(mw374,RowTable.r4157.form),(mw594,RowTable.r4159.form),(mw595,RowTable.r4163.form),(mw596,RowTable.r4164.form),(mw597,RowTable.r4166.form),(mw598,RowTable.r4167.form),(mw594,RowTable.r4168.form),(mw595,RowTable.r4172.form),(mw596,RowTable.r4173.form),(mw597,RowTable.r4175.form),(mw598,RowTable.r4176.form),(mw599,RowTable.r4177.form),(mw600,RowTable.r4178.form),(mw601,RowTable.r4180.form),(mw602,RowTable.r4181.form)]
theorem wb76_scan_common : scanOk common rows.toList 0 wb76 wb76q = true := by decide +kernel
theorem wb76_valid_common : valid rows common wb76 = true := (scan_valid_pairs rows common wb76 wb76q wb76_scan_common).1
theorem wb76q_eq : pairs rows wb76 = wb76q := (scan_valid_pairs rows common wb76 wb76q wb76_scan_common).2
def wb77 : Weights := [(2529,mw603),(2530,mw585),(2532,mw7),(2536,mw157),(2538,mw586),(2539,mw585),(2541,mw7),(2545,mw157),(2547,mw586),(2548,mw604),(2551,mw403),(2552,mw404),(2553,mw605),(2555,mw606),(2556,mw585)]
def wb77q : List (ℤ × Form) := [(mw603,RowTable.r4184.form),(mw585,RowTable.r4185.form),(mw7,RowTable.r4187.form),(mw157,RowTable.r4191.form),(mw586,RowTable.r4193.form),(mw585,RowTable.r4194.form),(mw7,RowTable.r4196.form),(mw157,RowTable.r4200.form),(mw586,RowTable.r4202.form),(mw604,RowTable.r4203.form),(mw403,RowTable.r4206.form),(mw404,RowTable.r4207.form),(mw605,RowTable.r4208.form),(mw606,RowTable.r4210.form),(mw585,RowTable.r4211.form)]
theorem wb77_scan_common : scanOk common rows.toList 0 wb77 wb77q = true := by decide +kernel
theorem wb77_valid_common : valid rows common wb77 = true := (scan_valid_pairs rows common wb77 wb77q wb77_scan_common).1
theorem wb77q_eq : pairs rows wb77 = wb77q := (scan_valid_pairs rows common wb77 wb77q wb77_scan_common).2
def wb78 : Weights := [(2560,mw6),(2562,mw157),(2563,mw607),(2564,mw608),(2565,mw585),(2569,mw6),(2571,mw157),(2572,mw607),(2573,mw608),(2574,mw599),(2577,mw609),(2578,mw602),(2579,mw610),(2580,mw611),(2582,mw288),(2583,mw612),(2586,mw613),(2587,mw415),(2590,mw614),(2591,mw615)]
def wb78q : List (ℤ × Form) := [(mw6,RowTable.r4215.form),(mw157,RowTable.r4217.form),(mw607,RowTable.r4218.form),(mw608,RowTable.r4219.form),(mw585,RowTable.r4220.form),(mw6,RowTable.r4224.form),(mw157,RowTable.r4226.form),(mw607,RowTable.r4227.form),(mw608,RowTable.r4228.form),(mw599,RowTable.r4229.form),(mw609,RowTable.r4232.form),(mw602,RowTable.r4233.form),(mw610,RowTable.r4234.form),(mw611,RowTable.r4235.form),(mw288,RowTable.r4237.form),(mw612,RowTable.r4238.form),(mw613,RowTable.r4241.form),(mw415,RowTable.r4242.form),(mw614,RowTable.r4245.form),(mw615,RowTable.r4246.form)]
theorem wb78_scan_common : scanOk common rows.toList 0 wb78 wb78q = true := by decide +kernel
theorem wb78_valid_common : valid rows common wb78 = true := (scan_valid_pairs rows common wb78 wb78q wb78_scan_common).1
theorem wb78q_eq : pairs rows wb78 = wb78q := (scan_valid_pairs rows common wb78 wb78q wb78_scan_common).2
def wb79 : Weights := [(2592,mw616),(2595,mw617),(2596,mw618),(2599,mw619),(2600,mw599),(2601,mw600),(2603,mw601),(2604,mw602),(2607,mw603),(2611,mw551),(2612,mw552),(2615,mw553),(2616,mw554),(2620,mw551),(2621,mw552)]
def wb79q : List (ℤ × Form) := [(mw616,RowTable.r4247.form),(mw617,RowTable.r4250.form),(mw618,RowTable.r4251.form),(mw619,RowTable.r4254.form),(mw599,RowTable.r4255.form),(mw600,RowTable.r4256.form),(mw601,RowTable.r4258.form),(mw602,RowTable.r4259.form),(mw603,RowTable.r4262.form),(mw551,RowTable.r4266.form),(mw552,RowTable.r4267.form),(mw553,RowTable.r4270.form),(mw554,RowTable.r4271.form),(mw551,RowTable.r4275.form),(mw552,RowTable.r4276.form)]
theorem wb79_scan_common : scanOk common rows.toList 0 wb79 wb79q = true := by decide +kernel
theorem wb79_valid_common : valid rows common wb79 = true := (scan_valid_pairs rows common wb79 wb79q wb79_scan_common).1
theorem wb79q_eq : pairs rows wb79 = wb79q := (scan_valid_pairs rows common wb79 wb79q wb79_scan_common).2
def wb80 : Weights := [(2624,mw553),(2625,mw554),(2626,mw588),(2628,mw620),(2629,mw621),(2632,mw261),(2633,mw622),(2634,mw288),(2637,mw583),(2638,mw423),(2639,mw623),(2643,mw288),(2646,mw583),(2647,mw423),(2648,mw623),(2652,mw624),(2654,mw625),(2655,mw626)]
def wb80q : List (ℤ × Form) := [(mw553,RowTable.r4279.form),(mw554,RowTable.r4280.form),(mw588,RowTable.r4281.form),(mw620,RowTable.r4283.form),(mw621,RowTable.r4284.form),(mw261,RowTable.r4287.form),(mw622,RowTable.r4288.form),(mw288,RowTable.r4289.form),(mw583,RowTable.r4292.form),(mw423,RowTable.r4293.form),(mw623,RowTable.r4294.form),(mw288,RowTable.r4298.form),(mw583,RowTable.r4301.form),(mw423,RowTable.r4302.form),(mw623,RowTable.r4303.form),(mw624,RowTable.r4307.form),(mw625,RowTable.r4309.form),(mw626,RowTable.r4310.form)]
theorem wb80_scan_common : scanOk common rows.toList 0 wb80 wb80q = true := by decide +kernel
theorem wb80_valid_common : valid rows common wb80 = true := (scan_valid_pairs rows common wb80 wb80q wb80_scan_common).1
theorem wb80q_eq : pairs rows wb80 = wb80q := (scan_valid_pairs rows common wb80 wb80q wb80_scan_common).2
def wb81 : Weights := [(2656,mw627),(2658,mw628),(2661,mw447),(2663,mw266),(2664,mw629),(2665,mw272),(2666,mw95),(2667,mw630),(2668,mw631),(2669,mw632),(2670,mw1),(2671,mw633),(2672,mw634),(2673,mw635),(2674,mw636),(2675,mw13),(2677,mw637),(2678,mw634),(2679,mw638),(2684,mw639)]
def wb81q : List (ℤ × Form) := [(mw627,RowTable.r4311.form),(mw628,RowTable.r4313.form),(mw447,RowTable.r4316.form),(mw266,RowTable.r4318.form),(mw629,RowTable.r4319.form),(mw272,RowTable.r4320.form),(mw95,RowTable.r4321.form),(mw630,RowTable.r4322.form),(mw631,RowTable.r4323.form),(mw632,RowTable.r886.form),(mw1,RowTable.r887.form),(mw633,RowTable.r4324.form),(mw634,RowTable.r889.form),(mw635,RowTable.r4325.form),(mw636,RowTable.r4326.form),(mw13,RowTable.r4327.form),(mw637,RowTable.r4329.form),(mw634,RowTable.r4330.form),(mw638,RowTable.r4331.form),(mw639,RowTable.r4334.form)]
theorem wb81_scan_common : scanOk common rows.toList 0 wb81 wb81q = true := by decide +kernel
theorem wb81_valid_common : valid rows common wb81 = true := (scan_valid_pairs rows common wb81 wb81q wb81_scan_common).1
theorem wb81q_eq : pairs rows wb81 = wb81q := (scan_valid_pairs rows common wb81 wb81q wb81_scan_common).2
def wb82 : Weights := [(2690,mw640),(2694,mw641)]
def wb82q : List (ℤ × Form) := [(mw640,RowTable.r4337.form),(mw641,RowTable.r4341.form)]
theorem wb82_scan_common : scanOk common rows.toList 0 wb82 wb82q = true := by decide +kernel
theorem wb82_valid_common : valid rows common wb82 = true := (scan_valid_pairs rows common wb82 wb82q wb82_scan_common).1
theorem wb82q_eq : pairs rows wb82 = wb82q := (scan_valid_pairs rows common wb82 wb82q wb82_scan_common).2
def wb83 : Weights := [(2810,mw642)]
def wb83q : List (ℤ × Form) := [(mw642,RowTable.r1028.form)]
theorem wb83_scan_active0_0 : scanOk active0_0 rows.toList 0 wb83 wb83q = true := by decide +kernel
theorem wb83_valid_active0_0 : valid rows active0_0 wb83 = true := (scan_valid_pairs rows active0_0 wb83 wb83q wb83_scan_active0_0).1
theorem wb83q_eq : pairs rows wb83 = wb83q := (scan_valid_pairs rows active0_0 wb83 wb83q wb83_scan_active0_0).2
theorem wb83_scan_active0_1 : scanOk active0_1 rows.toList 0 wb83 wb83q = true := by decide +kernel
theorem wb83_valid_active0_1 : valid rows active0_1 wb83 = true := (scan_valid_pairs rows active0_1 wb83 wb83q wb83_scan_active0_1).1
def wb84 : Weights := [(1,mw0),(4,mw1),(12,mw2),(14,mw3),(17,mw3),(18,mw4),(20,mw5),(31,mw7)]
def wb84q : List (ℤ × Form) := [(mw0,RowTable.r183.form),(mw1,RowTable.r2604.form),(mw2,RowTable.r1277.form),(mw3,RowTable.r1160.form),(mw3,RowTable.r1106.form),(mw4,RowTable.r1983.form),(mw5,RowTable.r1979.form),(mw7,RowTable.r2612.form)]
theorem wb84_scan_common : scanOk common rows.toList 0 wb84 wb84q = true := by decide +kernel
theorem wb84_valid_common : valid rows common wb84 = true := (scan_valid_pairs rows common wb84 wb84q wb84_scan_common).1
theorem wb84q_eq : pairs rows wb84 = wb84q := (scan_valid_pairs rows common wb84 wb84q wb84_scan_common).2
def wb85 : Weights := [(514,mw138),(518,mw139),(520,mw140),(521,mw79),(523,mw141),(524,mw643),(527,mw143),(528,mw17),(530,mw88),(531,mw17),(532,mw144),(533,mw107),(535,mw145),(537,mw17),(542,mw27)]
def wb85q : List (ℤ × Form) := [(mw138,RowTable.r1159.form),(mw139,RowTable.r1880.form),(mw140,RowTable.r435.form),(mw79,RowTable.r2754.form),(mw141,RowTable.r1089.form),(mw643,RowTable.r1862.form),(mw143,RowTable.r318.form),(mw17,RowTable.r1289.form),(mw88,RowTable.r2758.form),(mw17,RowTable.r279.form),(mw144,RowTable.r202.form),(mw107,RowTable.r2759.form),(mw145,RowTable.r414.form),(mw17,RowTable.r376.form),(mw27,RowTable.r2763.form)]
theorem wb85_scan_common : scanOk common rows.toList 0 wb85 wb85q = true := by decide +kernel
theorem wb85_valid_common : valid rows common wb85 = true := (scan_valid_pairs rows common wb85 wb85q wb85_scan_common).1
theorem wb85q_eq : pairs rows wb85 = wb85q := (scan_valid_pairs rows common wb85 wb85q wb85_scan_common).2
def wb86 : Weights := [(546,mw1),(548,mw146),(549,mw147),(550,mw644),(551,mw149),(552,mw1),(553,mw150),(557,mw1),(559,mw78),(562,mw150),(566,mw78),(568,mw151),(569,mw152),(570,mw1),(571,mw47),(572,mw123)]
def wb86q : List (ℤ × Form) := [(mw1,RowTable.r1287.form),(mw146,RowTable.r163.form),(mw147,RowTable.r1.form),(mw644,RowTable.r1158.form),(mw149,RowTable.r1921.form),(mw1,RowTable.r2764.form),(mw150,RowTable.r23.form),(mw1,RowTable.r2766.form),(mw78,RowTable.r1113.form),(mw150,RowTable.r208.form),(mw78,RowTable.r1310.form),(mw151,RowTable.r1184.form),(mw152,RowTable.r1928.form),(mw1,RowTable.r1336.form),(mw47,RowTable.r2769.form),(mw123,RowTable.r248.form)]
theorem wb86_scan_common : scanOk common rows.toList 0 wb86 wb86q = true := by decide +kernel
theorem wb86_valid_common : valid rows common wb86 = true := (scan_valid_pairs rows common wb86 wb86q wb86_scan_common).1
theorem wb86q_eq : pairs rows wb86 = wb86q := (scan_valid_pairs rows common wb86 wb86q wb86_scan_common).2
def wb87 : Weights := [(1955,mw6),(1957,mw372),(1959,mw495),(1960,mw448),(1961,mw7),(1965,mw312),(1968,mw496),(1970,mw497),(1972,mw498),(1974,mw499),(1975,mw500),(1976,mw645),(1980,mw6),(1982,mw646),(1983,mw647)]
def wb87q : List (ℤ × Form) := [(mw6,RowTable.r3613.form),(mw372,RowTable.r3615.form),(mw495,RowTable.r3617.form),(mw448,RowTable.r3618.form),(mw7,RowTable.r3619.form),(mw312,RowTable.r3623.form),(mw496,RowTable.r3626.form),(mw497,RowTable.r3628.form),(mw498,RowTable.r3630.form),(mw499,RowTable.r3632.form),(mw500,RowTable.r3633.form),(mw645,RowTable.r3634.form),(mw6,RowTable.r3638.form),(mw646,RowTable.r3640.form),(mw647,RowTable.r3641.form)]
theorem wb87_scan_common : scanOk common rows.toList 0 wb87 wb87q = true := by decide +kernel
theorem wb87_valid_common : valid rows common wb87 = true := (scan_valid_pairs rows common wb87 wb87q wb87_scan_common).1
theorem wb87q_eq : pairs rows wb87 = wb87q := (scan_valid_pairs rows common wb87 wb87q wb87_scan_common).2
def wb88 : Weights := [(2656,mw627),(2658,mw628),(2661,mw447),(2663,mw266),(2664,mw629),(2665,mw272),(2666,mw95),(2667,mw630),(2668,mw631),(2670,mw51),(2671,mw648),(2672,mw649),(2673,mw635),(2674,mw636),(2675,mw13),(2677,mw637),(2678,mw634),(2679,mw638),(2684,mw639)]
def wb88q : List (ℤ × Form) := [(mw627,RowTable.r4311.form),(mw628,RowTable.r4313.form),(mw447,RowTable.r4316.form),(mw266,RowTable.r4318.form),(mw629,RowTable.r4319.form),(mw272,RowTable.r4320.form),(mw95,RowTable.r4321.form),(mw630,RowTable.r4322.form),(mw631,RowTable.r4323.form),(mw51,RowTable.r887.form),(mw648,RowTable.r4324.form),(mw649,RowTable.r889.form),(mw635,RowTable.r4325.form),(mw636,RowTable.r4326.form),(mw13,RowTable.r4327.form),(mw637,RowTable.r4329.form),(mw634,RowTable.r4330.form),(mw638,RowTable.r4331.form),(mw639,RowTable.r4334.form)]
theorem wb88_scan_common : scanOk common rows.toList 0 wb88 wb88q = true := by decide +kernel
theorem wb88_valid_common : valid rows common wb88 = true := (scan_valid_pairs rows common wb88 wb88q wb88_scan_common).1
theorem wb88q_eq : pairs rows wb88 = wb88q := (scan_valid_pairs rows common wb88 wb88q wb88_scan_common).2
def wb89 : Weights := [(2807,mw301),(2808,mw302)]
def wb89q : List (ℤ × Form) := [(mw301,RowTable.r1025.form),(mw302,RowTable.r1026.form)]
theorem wb89_scan_common : scanOk common rows.toList 0 wb89 wb89q = true := by decide +kernel
theorem wb89_valid_common : valid rows common wb89 = true := (scan_valid_pairs rows common wb89 wb89q wb89_scan_common).1
theorem wb89q_eq : pairs rows wb89 = wb89q := (scan_valid_pairs rows common wb89 wb89q wb89_scan_common).2
def wb90 : Weights := [(2816,mw650)]
def wb90q : List (ℤ × Form) := [(mw650,RowTable.r1034.form)]
theorem wb90_scan_active1_0 : scanOk active1_0 rows.toList 0 wb90 wb90q = true := by decide +kernel
theorem wb90_valid_active1_0 : valid rows active1_0 wb90 = true := (scan_valid_pairs rows active1_0 wb90 wb90q wb90_scan_active1_0).1
theorem wb90q_eq : pairs rows wb90 = wb90q := (scan_valid_pairs rows active1_0 wb90 wb90q wb90_scan_active1_0).2
theorem wb90_scan_active2_0 : scanOk active2_0 rows.toList 0 wb90 wb90q = true := by decide +kernel
theorem wb90_valid_active2_0 : valid rows active2_0 wb90 = true := (scan_valid_pairs rows active2_0 wb90 wb90q wb90_scan_active2_0).1
def wb91 : Weights := [(64,mw18),(65,mw19),(69,mw20),(70,mw643),(71,mw21),(74,mw22),(75,mw23),(77,mw24),(78,mw25),(79,mw1),(81,mw26),(82,mw27),(84,mw28),(85,mw29),(86,mw27),(88,mw1),(89,mw7),(91,mw30),(93,mw24)]
def wb91q : List (ℤ × Form) := [(mw18,RowTable.r2619.form),(mw19,RowTable.r2620.form),(mw20,RowTable.r185.form),(mw643,RowTable.r1861.form),(mw21,RowTable.r379.form),(mw22,RowTable.r2624.form),(mw23,RowTable.r1090.form),(mw24,RowTable.r266.form),(mw25,RowTable.r1088.form),(mw1,RowTable.r1954.form),(mw26,RowTable.r2015.form),(mw27,RowTable.r1242.form),(mw28,RowTable.r9.form),(mw29,RowTable.r73.form),(mw27,RowTable.r2625.form),(mw1,RowTable.r1103.form),(mw7,RowTable.r2626.form),(mw30,RowTable.r26.form),(mw24,RowTable.r2022.form)]
theorem wb91_scan_common : scanOk common rows.toList 0 wb91 wb91q = true := by decide +kernel
theorem wb91_valid_common : valid rows common wb91 = true := (scan_valid_pairs rows common wb91 wb91q wb91_scan_common).1
theorem wb91q_eq : pairs rows wb91 = wb91q := (scan_valid_pairs rows common wb91 wb91q wb91_scan_common).2
def wb92 : Weights := [(1026,mw4),(1029,mw161),(1033,mw1),(1034,mw116),(1036,mw644),(1037,mw250),(1038,mw251),(1040,mw252),(1041,mw1),(1042,mw27),(1046,mw253),(1048,mw254),(1049,mw132),(1050,mw27),(1051,mw7),(1052,mw255),(1054,mw256),(1055,mw49)]
def wb92q : List (ℤ × Form) := [(mw4,RowTable.r1920.form),(mw161,RowTable.r1960.form),(mw1,RowTable.r2887.form),(mw116,RowTable.r327.form),(mw644,RowTable.r1154.form),(mw250,RowTable.r1230.form),(mw251,RowTable.r421.form),(mw252,RowTable.r1098.form),(mw1,RowTable.r1288.form),(mw27,RowTable.r2889.form),(mw253,RowTable.r433.form),(mw254,RowTable.r410.form),(mw132,RowTable.r253.form),(mw27,RowTable.r2891.form),(mw7,RowTable.r2892.form),(mw255,RowTable.r447.form),(mw256,RowTable.r1087.form),(mw49,RowTable.r276.form)]
theorem wb92_scan_common : scanOk common rows.toList 0 wb92 wb92q = true := by decide +kernel
theorem wb92_valid_common : valid rows common wb92 = true := (scan_valid_pairs rows common wb92 wb92q wb92_scan_common).1
theorem wb92q_eq : pairs rows wb92 = wb92q := (scan_valid_pairs rows common wb92 wb92q wb92_scan_common).2
def wb93 : Weights := [(1955,mw6),(1957,mw372),(1959,mw495),(1960,mw448),(1961,mw7),(1965,mw312),(1968,mw645),(1972,mw6),(1974,mw646),(1975,mw647),(1976,mw645),(1980,mw6),(1982,mw646),(1983,mw647)]
def wb93q : List (ℤ × Form) := [(mw6,RowTable.r3613.form),(mw372,RowTable.r3615.form),(mw495,RowTable.r3617.form),(mw448,RowTable.r3618.form),(mw7,RowTable.r3619.form),(mw312,RowTable.r3623.form),(mw645,RowTable.r3626.form),(mw6,RowTable.r3630.form),(mw646,RowTable.r3632.form),(mw647,RowTable.r3633.form),(mw645,RowTable.r3634.form),(mw6,RowTable.r3638.form),(mw646,RowTable.r3640.form),(mw647,RowTable.r3641.form)]
theorem wb93_scan_common : scanOk common rows.toList 0 wb93 wb93q = true := by decide +kernel
theorem wb93_valid_common : valid rows common wb93 = true := (scan_valid_pairs rows common wb93 wb93q wb93_scan_common).1
theorem wb93q_eq : pairs rows wb93 = wb93q := (scan_valid_pairs rows common wb93 wb93q wb93_scan_common).2
def wb94 : Weights := [(2807,mw632),(2809,mw652)]
def wb94q : List (ℤ × Form) := [(mw632,RowTable.r1025.form),(mw652,RowTable.r1027.form)]
theorem wb94_scan_active1_1 : scanOk active1_1 rows.toList 0 wb94 wb94q = true := by decide +kernel
theorem wb94_valid_active1_1 : valid rows active1_1 wb94 = true := (scan_valid_pairs rows active1_1 wb94 wb94q wb94_scan_active1_1).1
theorem wb94q_eq : pairs rows wb94 = wb94q := (scan_valid_pairs rows active1_1 wb94 wb94q wb94_scan_active1_1).2
theorem wb94_scan_active3_1 : scanOk active3_1 rows.toList 0 wb94 wb94q = true := by decide +kernel
theorem wb94_valid_active3_1 : valid rows active3_1 wb94 = true := (scan_valid_pairs rows active3_1 wb94 wb94q wb94_scan_active3_1).1
def wb95 : Weights := [(1,mw653),(4,mw654),(12,mw655),(14,mw656),(17,mw656),(18,mw657),(20,mw658),(31,mw659)]
def wb95q : List (ℤ × Form) := [(mw653,RowTable.r183.form),(mw654,RowTable.r2604.form),(mw655,RowTable.r1277.form),(mw656,RowTable.r1160.form),(mw656,RowTable.r1106.form),(mw657,RowTable.r1983.form),(mw658,RowTable.r1979.form),(mw659,RowTable.r2612.form)]
theorem wb95_scan_common : scanOk common rows.toList 0 wb95 wb95q = true := by decide +kernel
theorem wb95_valid_common : valid rows common wb95 = true := (scan_valid_pairs rows common wb95 wb95q wb95_scan_common).1
theorem wb95q_eq : pairs rows wb95 = wb95q := (scan_valid_pairs rows common wb95 wb95q wb95_scan_common).2
def wb96 : Weights := [(32,mw660),(34,mw661),(35,mw662),(41,mw663),(44,mw664),(46,mw654),(48,mw665),(52,mw666),(59,mw654),(60,mw667),(62,mw668),(63,mw669)]
def wb96q : List (ℤ × Form) := [(mw660,RowTable.r1997.form),(mw661,RowTable.r1101.form),(mw662,RowTable.r16.form),(mw663,RowTable.r239.form),(mw664,RowTable.r1919.form),(mw654,RowTable.r2613.form),(mw665,RowTable.r2615.form),(mw666,RowTable.r1878.form),(mw654,RowTable.r2618.form),(mw667,RowTable.r1948.form),(mw668,RowTable.r1866.form),(mw669,RowTable.r294.form)]
theorem wb96_scan_common : scanOk common rows.toList 0 wb96 wb96q = true := by decide +kernel
theorem wb96_valid_common : valid rows common wb96 = true := (scan_valid_pairs rows common wb96 wb96q wb96_scan_common).1
theorem wb96q_eq : pairs rows wb96 = wb96q := (scan_valid_pairs rows common wb96 wb96q wb96_scan_common).2
def wb97 : Weights := [(64,mw670),(65,mw671),(69,mw672),(71,mw673),(74,mw674),(75,mw675),(77,mw676),(78,mw677),(79,mw654),(81,mw678),(82,mw679),(84,mw680),(85,mw681),(86,mw679),(88,mw654),(89,mw659),(91,mw682),(93,mw676)]
def wb97q : List (ℤ × Form) := [(mw670,RowTable.r2619.form),(mw671,RowTable.r2620.form),(mw672,RowTable.r185.form),(mw673,RowTable.r379.form),(mw674,RowTable.r2624.form),(mw675,RowTable.r1090.form),(mw676,RowTable.r266.form),(mw677,RowTable.r1088.form),(mw654,RowTable.r1954.form),(mw678,RowTable.r2015.form),(mw679,RowTable.r1242.form),(mw680,RowTable.r9.form),(mw681,RowTable.r73.form),(mw679,RowTable.r2625.form),(mw654,RowTable.r1103.form),(mw659,RowTable.r2626.form),(mw682,RowTable.r26.form),(mw676,RowTable.r2022.form)]
theorem wb97_scan_common : scanOk common rows.toList 0 wb97 wb97q = true := by decide +kernel
theorem wb97_valid_common : valid rows common wb97 = true := (scan_valid_pairs rows common wb97 wb97q wb97_scan_common).1
theorem wb97q_eq : pairs rows wb97 = wb97q := (scan_valid_pairs rows common wb97 wb97q wb97_scan_common).2
def wb98 : Weights := [(97,mw683),(102,mw654),(103,mw684),(105,mw685),(107,mw686),(108,mw687),(118,mw688),(119,mw689),(120,mw690)]
def wb98q : List (ℤ × Form) := [(mw683,RowTable.r101.form),(mw654,RowTable.r2630.form),(mw684,RowTable.r137.form),(mw685,RowTable.r2631.form),(mw686,RowTable.r172.form),(mw687,RowTable.r124.form),(mw688,RowTable.r1982.form),(mw689,RowTable.r1879.form),(mw690,RowTable.r458.form)]
theorem wb98_scan_common : scanOk common rows.toList 0 wb98 wb98q = true := by decide +kernel
theorem wb98_valid_common : valid rows common wb98 = true := (scan_valid_pairs rows common wb98 wb98q wb98_scan_common).1
theorem wb98q_eq : pairs rows wb98 = wb98q := (scan_valid_pairs rows common wb98 wb98q wb98_scan_common).2
def wb99 : Weights := [(131,mw691),(132,mw692),(133,mw693),(138,mw656),(140,mw676),(145,mw694),(148,mw695),(151,mw654),(154,mw696),(157,mw697)]
def wb99q : List (ℤ × Form) := [(mw691,RowTable.r2642.form),(mw692,RowTable.r50.form),(mw693,RowTable.r2027.form),(mw656,RowTable.r2646.form),(mw676,RowTable.r393.form),(mw694,RowTable.r1923.form),(mw695,RowTable.r197.form),(mw654,RowTable.r1343.form),(mw696,RowTable.r1074.form),(mw697,RowTable.r1130.form)]
theorem wb99_scan_common : scanOk common rows.toList 0 wb99 wb99q = true := by decide +kernel
theorem wb99_valid_common : valid rows common wb99 = true := (scan_valid_pairs rows common wb99 wb99q wb99_scan_common).1
theorem wb99q_eq : pairs rows wb99 = wb99q := (scan_valid_pairs rows common wb99 wb99q wb99_scan_common).2
def wb100 : Weights := [(163,mw698),(168,mw672),(169,mw699),(173,mw700),(174,mw654),(181,mw669),(182,mw701),(186,mw702),(187,mw703),(188,mw704),(189,mw669),(191,mw679)]
def wb100q : List (ℤ × Form) := [(mw698,RowTable.r1075.form),(mw672,RowTable.r326.form),(mw699,RowTable.r2657.form),(mw700,RowTable.r1896.form),(mw654,RowTable.r473.form),(mw669,RowTable.r2011.form),(mw701,RowTable.r1293.form),(mw702,RowTable.r70.form),(mw703,RowTable.r229.form),(mw704,RowTable.r293.form),(mw669,RowTable.r290.form),(mw679,RowTable.r2664.form)]
theorem wb100_scan_common : scanOk common rows.toList 0 wb100 wb100q = true := by decide +kernel
theorem wb100_valid_common : valid rows common wb100 = true := (scan_valid_pairs rows common wb100 wb100q wb100_scan_common).1
theorem wb100q_eq : pairs rows wb100 = wb100q := (scan_valid_pairs rows common wb100 wb100q wb100_scan_common).2
def wb101 : Weights := [(192,mw674),(194,mw654),(195,mw705),(196,mw706),(197,mw707),(200,mw670),(203,mw708),(204,mw709),(205,mw694),(208,mw710),(210,mw711),(212,mw712),(213,mw713),(214,mw714),(215,mw715),(216,mw716),(217,mw717)]
def wb101q : List (ℤ × Form) := [(mw674,RowTable.r2665.form),(mw654,RowTable.r160.form),(mw705,RowTable.r356.form),(mw706,RowTable.r1233.form),(mw707,RowTable.r1927.form),(mw670,RowTable.r2667.form),(mw708,RowTable.r1143.form),(mw709,RowTable.r2669.form),(mw694,RowTable.r1953.form),(mw710,RowTable.r1904.form),(mw711,RowTable.r1064.form),(mw712,RowTable.r2671.form),(mw713,RowTable.r196.form),(mw714,RowTable.r1323.form),(mw715,RowTable.r1933.form),(mw716,RowTable.r2672.form),(mw717,RowTable.r2673.form)]
theorem wb101_scan_common : scanOk common rows.toList 0 wb101 wb101q = true := by decide +kernel
theorem wb101_valid_common : valid rows common wb101 = true := (scan_valid_pairs rows common wb101 wb101q wb101_scan_common).1
theorem wb101q_eq : pairs rows wb101 = wb101q := (scan_valid_pairs rows common wb101 wb101q wb101_scan_common).2
def wb102 : Weights := [(224,mw718),(225,mw719),(226,mw720),(228,mw721),(229,mw722),(230,mw723),(232,mw683),(234,mw724),(235,mw725),(236,mw653),(239,mw667),(241,mw669),(242,mw726),(247,mw693),(248,mw727),(249,mw654),(250,mw728),(251,mw676),(253,mw729),(254,mw730)]
def wb102q : List (ℤ × Form) := [(mw718,RowTable.r184.form),(mw719,RowTable.r2676.form),(mw720,RowTable.r1183.form),(mw721,RowTable.r286.form),(mw722,RowTable.r21.form),(mw723,RowTable.r1221.form),(mw683,RowTable.r1875.form),(mw724,RowTable.r1930.form),(mw725,RowTable.r58.form),(mw653,RowTable.r2677.form),(mw667,RowTable.r1874.form),(mw669,RowTable.r2031.form),(mw726,RowTable.r319.form),(mw693,RowTable.r2008.form),(mw727,RowTable.r2680.form),(mw654,RowTable.r1068.form),(mw728,RowTable.r426.form),(mw676,RowTable.r92.form),(mw729,RowTable.r296.form),(mw730,RowTable.r1071.form)]
theorem wb102_scan_common : scanOk common rows.toList 0 wb102 wb102q = true := by decide +kernel
theorem wb102_valid_common : valid rows common wb102 = true := (scan_valid_pairs rows common wb102 wb102q wb102_scan_common).1
theorem wb102q_eq : pairs rows wb102 = wb102q := (scan_valid_pairs rows common wb102 wb102q wb102_scan_common).2
def wb103 : Weights := [(256,mw669),(257,mw676),(258,mw698),(263,mw700),(264,mw654),(267,mw730),(268,mw701),(269,mw654),(270,mw731),(272,mw732),(274,mw733),(275,mw734),(277,mw735),(281,mw736),(282,mw737),(285,mw738),(287,mw739)]
def wb103q : List (ℤ × Form) := [(mw669,RowTable.r247.form),(mw676,RowTable.r2009.form),(mw698,RowTable.r1082.form),(mw700,RowTable.r1931.form),(mw654,RowTable.r54.form),(mw730,RowTable.r2686.form),(mw701,RowTable.r2687.form),(mw654,RowTable.r2688.form),(mw731,RowTable.r2689.form),(mw732,RowTable.r267.form),(mw733,RowTable.r299.form),(mw734,RowTable.r252.form),(mw735,RowTable.r1959.form),(mw736,RowTable.r1141.form),(mw737,RowTable.r55.form),(mw738,RowTable.r430.form),(mw739,RowTable.r224.form)]
theorem wb103_scan_common : scanOk common rows.toList 0 wb103 wb103q = true := by decide +kernel
theorem wb103_valid_common : valid rows common wb103 = true := (scan_valid_pairs rows common wb103 wb103q wb103_scan_common).1
theorem wb103q_eq : pairs rows wb103 = wb103q := (scan_valid_pairs rows common wb103 wb103q wb103_scan_common).2
def wb104 : Weights := [(288,mw740),(292,mw741),(293,mw742),(298,mw743),(301,mw744),(302,mw669),(303,mw676),(311,mw745),(312,mw730),(314,mw736),(315,mw717),(319,mw746)]
def wb104q : List (ℤ × Form) := [(mw740,RowTable.r2692.form),(mw741,RowTable.r241.form),(mw742,RowTable.r415.form),(mw743,RowTable.r295.form),(mw744,RowTable.r1148.form),(mw669,RowTable.r284.form),(mw676,RowTable.r2050.form),(mw745,RowTable.r1981.form),(mw730,RowTable.r2698.form),(mw736,RowTable.r1994.form),(mw717,RowTable.r1991.form),(mw746,RowTable.r363.form)]
theorem wb104_scan_common : scanOk common rows.toList 0 wb104 wb104q = true := by decide +kernel
theorem wb104_valid_common : valid rows common wb104 = true := (scan_valid_pairs rows common wb104 wb104q wb104_scan_common).1
theorem wb104q_eq : pairs rows wb104 = wb104q := (scan_valid_pairs rows common wb104 wb104q wb104_scan_common).2
def wb105 : Weights := [(320,mw747),(324,mw748),(326,mw713),(328,mw669),(330,mw749),(331,mw750),(332,mw751),(336,mw752),(337,mw659),(339,mw678),(347,mw753),(348,mw754),(351,mw755)]
def wb105q : List (ℤ × Form) := [(mw747,RowTable.r2699.form),(mw748,RowTable.r373.form),(mw713,RowTable.r324.form),(mw669,RowTable.r2024.form),(mw749,RowTable.r2703.form),(mw750,RowTable.r2704.form),(mw751,RowTable.r1227.form),(mw752,RowTable.r2706.form),(mw659,RowTable.r1905.form),(mw678,RowTable.r2035.form),(mw753,RowTable.r68.form),(mw754,RowTable.r381.form),(mw755,RowTable.r352.form)]
theorem wb105_scan_common : scanOk common rows.toList 0 wb105 wb105q = true := by decide +kernel
theorem wb105_valid_common : valid rows common wb105 = true := (scan_valid_pairs rows common wb105 wb105q wb105_scan_common).1
theorem wb105q_eq : pairs rows wb105 = wb105q := (scan_valid_pairs rows common wb105 wb105q wb105_scan_common).2
def wb106 : Weights := [(354,mw756),(355,mw676),(356,mw757),(357,mw654),(359,mw758),(365,mw759),(370,mw760),(371,mw733),(378,mw761),(380,mw654),(383,mw693)]
def wb106q : List (ℤ × Form) := [(mw756,RowTable.r11.form),(mw676,RowTable.r322.form),(mw757,RowTable.r394.form),(mw654,RowTable.r461.form),(mw758,RowTable.r181.form),(mw759,RowTable.r2710.form),(mw760,RowTable.r168.form),(mw733,RowTable.r391.form),(mw761,RowTable.r35.form),(mw654,RowTable.r1153.form),(mw693,RowTable.r2021.form)]
theorem wb106_scan_common : scanOk common rows.toList 0 wb106 wb106q = true := by decide +kernel
theorem wb106_valid_common : valid rows common wb106 = true := (scan_valid_pairs rows common wb106 wb106q wb106_scan_common).1
theorem wb106q_eq : pairs rows wb106 = wb106q := (scan_valid_pairs rows common wb106 wb106q wb106_scan_common).2
def wb107 : Weights := [(386,mw762),(388,mw763),(390,mw764),(391,mw765),(392,mw727),(393,mw654),(395,mw766),(396,mw767),(399,mw768),(400,mw679),(402,mw732),(403,mw769),(405,mw763),(409,mw770),(412,mw654),(413,mw734),(415,mw693)]
def wb107q : List (ℤ × Form) := [(mw762,RowTable.r85.form),(mw763,RowTable.r1163.form),(mw764,RowTable.r1281.form),(mw765,RowTable.r1958.form),(mw727,RowTable.r2715.form),(mw654,RowTable.r2716.form),(mw766,RowTable.r2002.form),(mw767,RowTable.r1903.form),(mw768,RowTable.r212.form),(mw679,RowTable.r2718.form),(mw732,RowTable.r387.form),(mw769,RowTable.r383.form),(mw763,RowTable.r1170.form),(mw770,RowTable.r2720.form),(mw654,RowTable.r1987.form),(mw734,RowTable.r1165.form),(mw693,RowTable.r2049.form)]
theorem wb107_scan_common : scanOk common rows.toList 0 wb107 wb107q = true := by decide +kernel
theorem wb107_valid_common : valid rows common wb107 = true := (scan_valid_pairs rows common wb107 wb107q wb107_scan_common).1
theorem wb107q_eq : pairs rows wb107 = wb107q := (scan_valid_pairs rows common wb107 wb107q wb107_scan_common).2
def wb108 : Weights := [(418,mw659),(422,mw771),(423,mw772),(428,mw773),(431,mw774),(432,mw775),(433,mw656),(434,mw669),(437,mw663),(441,mw776),(442,mw777),(443,mw778)]
def wb108q : List (ℤ × Form) := [(mw659,RowTable.r2724.form),(mw771,RowTable.r127.form),(mw772,RowTable.r1093.form),(mw773,RowTable.r444.form),(mw774,RowTable.r109.form),(mw775,RowTable.r80.form),(mw656,RowTable.r1152.form),(mw669,RowTable.r2052.form),(mw663,RowTable.r56.form),(mw776,RowTable.r5.form),(mw777,RowTable.r2729.form),(mw778,RowTable.r2730.form)]
theorem wb108_scan_common : scanOk common rows.toList 0 wb108 wb108q = true := by decide +kernel
theorem wb108_valid_common : valid rows common wb108 = true := (scan_valid_pairs rows common wb108 wb108q wb108_scan_common).1
theorem wb108q_eq : pairs rows wb108 = wb108q := (scan_valid_pairs rows common wb108 wb108q wb108_scan_common).2
def wb109 : Weights := [(455,mw779),(459,mw732),(460,mw780),(462,mw781),(464,mw654),(467,mw782),(470,mw654),(475,mw783),(477,mw784),(479,mw785)]
def wb109q : List (ℤ × Form) := [(mw779,RowTable.r251.form),(mw732,RowTable.r219.form),(mw780,RowTable.r1902.form),(mw781,RowTable.r1102.form),(mw654,RowTable.r1156.form),(mw782,RowTable.r223.form),(mw654,RowTable.r2737.form),(mw783,RowTable.r405.form),(mw784,RowTable.r459.form),(mw785,RowTable.r1084.form)]
theorem wb109_scan_common : scanOk common rows.toList 0 wb109 wb109q = true := by decide +kernel
theorem wb109_valid_common : valid rows common wb109 = true := (scan_valid_pairs rows common wb109 wb109q wb109_scan_common).1
theorem wb109q_eq : pairs rows wb109 = wb109q := (scan_valid_pairs rows common wb109 wb109q wb109_scan_common).2
def wb110 : Weights := [(480,mw752),(481,mw654),(483,mw654),(485,mw654),(486,mw718),(493,mw786),(496,mw676),(500,mw787),(503,mw783),(504,mw763),(505,mw788),(507,mw659),(510,mw789)]
def wb110q : List (ℤ × Form) := [(mw752,RowTable.r2740.form),(mw654,RowTable.r2741.form),(mw654,RowTable.r1069.form),(mw654,RowTable.r2744.form),(mw718,RowTable.r236.form),(mw786,RowTable.r12.form),(mw676,RowTable.r2029.form),(mw787,RowTable.r3.form),(mw783,RowTable.r66.form),(mw763,RowTable.r1171.form),(mw788,RowTable.r232.form),(mw659,RowTable.r2749.form),(mw789,RowTable.r1043.form)]
theorem wb110_scan_common : scanOk common rows.toList 0 wb110 wb110q = true := by decide +kernel
theorem wb110_valid_common : valid rows common wb110 = true := (scan_valid_pairs rows common wb110 wb110q wb110_scan_common).1
theorem wb110q_eq : pairs rows wb110 = wb110q := (scan_valid_pairs rows common wb110 wb110q wb110_scan_common).2
def wb111 : Weights := [(514,mw790),(518,mw791),(520,mw792),(521,mw731),(523,mw793),(527,mw794),(528,mw669),(530,mw740),(531,mw669),(532,mw795),(533,mw759),(535,mw796),(537,mw669),(542,mw679)]
def wb111q : List (ℤ × Form) := [(mw790,RowTable.r1159.form),(mw791,RowTable.r1880.form),(mw792,RowTable.r435.form),(mw731,RowTable.r2754.form),(mw793,RowTable.r1089.form),(mw794,RowTable.r318.form),(mw669,RowTable.r1289.form),(mw740,RowTable.r2758.form),(mw669,RowTable.r279.form),(mw795,RowTable.r202.form),(mw759,RowTable.r2759.form),(mw796,RowTable.r414.form),(mw669,RowTable.r376.form),(mw679,RowTable.r2763.form)]
theorem wb111_scan_common : scanOk common rows.toList 0 wb111 wb111q = true := by decide +kernel
theorem wb111_valid_common : valid rows common wb111 = true := (scan_valid_pairs rows common wb111 wb111q wb111_scan_common).1
theorem wb111q_eq : pairs rows wb111 = wb111q := (scan_valid_pairs rows common wb111 wb111q wb111_scan_common).2
def wb112 : Weights := [(546,mw654),(548,mw797),(549,mw798),(550,mw799),(551,mw800),(552,mw654),(553,mw801),(557,mw654),(559,mw730),(562,mw801),(566,mw730),(568,mw802),(569,mw803),(570,mw654),(571,mw699),(572,mw775)]
def wb112q : List (ℤ × Form) := [(mw654,RowTable.r1287.form),(mw797,RowTable.r163.form),(mw798,RowTable.r1.form),(mw799,RowTable.r1158.form),(mw800,RowTable.r1921.form),(mw654,RowTable.r2764.form),(mw801,RowTable.r23.form),(mw654,RowTable.r2766.form),(mw730,RowTable.r1113.form),(mw801,RowTable.r208.form),(mw730,RowTable.r1310.form),(mw802,RowTable.r1184.form),(mw803,RowTable.r1928.form),(mw654,RowTable.r1336.form),(mw699,RowTable.r2769.form),(mw775,RowTable.r248.form)]
theorem wb112_scan_common : scanOk common rows.toList 0 wb112 wb112q = true := by decide +kernel
theorem wb112_valid_common : valid rows common wb112 = true := (scan_valid_pairs rows common wb112 wb112q wb112_scan_common).1
theorem wb112q_eq : pairs rows wb112 = wb112q := (scan_valid_pairs rows common wb112 wb112q wb112_scan_common).2
def wb113 : Weights := [(576,mw804),(577,mw655),(579,mw805),(580,mw806),(581,mw669),(583,mw807),(585,mw808),(589,mw809),(590,mw669),(591,mw679),(593,mw810),(594,mw654),(597,mw811),(598,mw654),(599,mw812),(601,mw813),(604,mw814),(605,mw815),(606,mw717)]
def wb113q : List (ℤ × Form) := [(mw804,RowTable.r166.form),(mw655,RowTable.r1236.form),(mw805,RowTable.r242.form),(mw806,RowTable.r2770.form),(mw669,RowTable.r2037.form),(mw807,RowTable.r175.form),(mw808,RowTable.r2772.form),(mw809,RowTable.r1996.form),(mw669,RowTable.r1291.form),(mw679,RowTable.r2773.form),(mw810,RowTable.r2775.form),(mw654,RowTable.r257.form),(mw811,RowTable.r312.form),(mw654,RowTable.r1078.form),(mw812,RowTable.r2776.form),(mw813,RowTable.r130.form),(mw814,RowTable.r1192.form),(mw815,RowTable.r1094.form),(mw717,RowTable.r1992.form)]
theorem wb113_scan_common : scanOk common rows.toList 0 wb113 wb113q = true := by decide +kernel
theorem wb113_valid_common : valid rows common wb113 = true := (scan_valid_pairs rows common wb113 wb113q wb113_scan_common).1
theorem wb113q_eq : pairs rows wb113 = wb113q := (scan_valid_pairs rows common wb113 wb113q wb113_scan_common).2
def wb114 : Weights := [(609,mw744),(610,mw816),(611,mw817),(614,mw818),(620,mw819),(621,mw820),(623,mw821),(624,mw679),(626,mw654),(629,mw712),(632,mw822),(634,mw736),(638,mw823)]
def wb114q : List (ℤ × Form) := [(mw744,RowTable.r1147.form),(mw816,RowTable.r152.form),(mw817,RowTable.r1985.form),(mw818,RowTable.r20.form),(mw819,RowTable.r2780.form),(mw820,RowTable.r2781.form),(mw821,RowTable.r416.form),(mw679,RowTable.r2783.form),(mw654,RowTable.r1079.form),(mw712,RowTable.r2784.form),(mw822,RowTable.r1963.form),(mw736,RowTable.r1140.form),(mw823,RowTable.r112.form)]
theorem wb114_scan_common : scanOk common rows.toList 0 wb114 wb114q = true := by decide +kernel
theorem wb114_valid_common : valid rows common wb114 = true := (scan_valid_pairs rows common wb114 wb114q wb114_scan_common).1
theorem wb114q_eq : pairs rows wb114 = wb114q := (scan_valid_pairs rows common wb114 wb114q wb114_scan_common).2
def wb115 : Weights := [(641,mw824),(645,mw825),(647,mw814),(649,mw826),(650,mw827),(651,mw654),(652,mw828),(655,mw768),(658,mw789),(660,mw679),(662,mw829),(665,mw830),(667,mw831),(670,mw832)]
def wb115q : List (ℤ × Form) := [(mw824,RowTable.r1285.form),(mw825,RowTable.r1917.form),(mw814,RowTable.r1275.form),(mw826,RowTable.r314.form),(mw827,RowTable.r328.form),(mw654,RowTable.r1104.form),(mw828,RowTable.r1986.form),(mw768,RowTable.r231.form),(mw789,RowTable.r1111.form),(mw679,RowTable.r1247.form),(mw829,RowTable.r94.form),(mw830,RowTable.r1081.form),(mw831,RowTable.r1107.form),(mw832,RowTable.r1095.form)]
theorem wb115_scan_common : scanOk common rows.toList 0 wb115 wb115q = true := by decide +kernel
theorem wb115_valid_common : valid rows common wb115 = true := (scan_valid_pairs rows common wb115 wb115q wb115_scan_common).1
theorem wb115q_eq : pairs rows wb115 = wb115q := (scan_valid_pairs rows common wb115 wb115q wb115_scan_common).2
def wb116 : Weights := [(704,mw844),(705,mw752),(707,mw712),(709,mw845),(710,mw805),(714,mw846),(716,mw847),(720,mw672),(721,mw654),(723,mw848),(733,mw706),(734,mw810),(735,mw655)]
def wb116q : List (ℤ × Form) := [(mw844,RowTable.r428.form),(mw752,RowTable.r2798.form),(mw712,RowTable.r2800.form),(mw845,RowTable.r1149.form),(mw805,RowTable.r154.form),(mw846,RowTable.r1100.form),(mw847,RowTable.r158.form),(mw672,RowTable.r48.form),(mw654,RowTable.r1229.form),(mw848,RowTable.r217.form),(mw706,RowTable.r1243.form),(mw810,RowTable.r2806.form),(mw655,RowTable.r1272.form)]
theorem wb116_scan_common : scanOk common rows.toList 0 wb116 wb116q = true := by decide +kernel
theorem wb116_valid_common : valid rows common wb116 = true := (scan_valid_pairs rows common wb116 wb116q wb116_scan_common).1
theorem wb116q_eq : pairs rows wb116 = wb116q := (scan_valid_pairs rows common wb116 wb116q wb116_scan_common).2
def wb117 : Weights := [(736,mw749),(741,mw694),(744,mw818),(746,mw849),(752,mw850),(754,mw730),(757,mw851),(759,mw669),(762,mw654)]
def wb117q : List (ℤ × Form) := [(mw749,RowTable.r2807.form),(mw694,RowTable.r2809.form),(mw818,RowTable.r1929.form),(mw849,RowTable.r2017.form),(mw850,RowTable.r1083.form),(mw730,RowTable.r1073.form),(mw851,RowTable.r0.form),(mw669,RowTable.r1284.form),(mw654,RowTable.r1155.form)]
theorem wb117_scan_common : scanOk common rows.toList 0 wb117 wb117q = true := by decide +kernel
theorem wb117_valid_common : valid rows common wb117 = true := (scan_valid_pairs rows common wb117 wb117q wb117_scan_common).1
theorem wb117q_eq : pairs rows wb117 = wb117q := (scan_valid_pairs rows common wb117 wb117q wb117_scan_common).2
def wb118 : Weights := [(769,mw852),(771,mw853),(772,mw679),(774,mw854),(775,mw676),(777,mw668),(778,mw843),(787,mw842),(790,mw768),(791,mw810),(794,mw855),(798,mw676)]
def wb118q : List (ℤ × Form) := [(mw852,RowTable.r1112.form),(mw853,RowTable.r434.form),(mw679,RowTable.r1239.form),(mw854,RowTable.r448.form),(mw676,RowTable.r1838.form),(mw668,RowTable.r1978.form),(mw843,RowTable.r177.form),(mw842,RowTable.r2823.form),(mw768,RowTable.r207.form),(mw810,RowTable.r2825.form),(mw855,RowTable.r275.form),(mw676,RowTable.r1839.form)]
theorem wb118_scan_common : scanOk common rows.toList 0 wb118 wb118q = true := by decide +kernel
theorem wb118_valid_common : valid rows common wb118 = true := (scan_valid_pairs rows common wb118 wb118q wb118_scan_common).1
theorem wb118q_eq : pairs rows wb118 = wb118q := (scan_valid_pairs rows common wb118 wb118q wb118_scan_common).2
def wb119 : Weights := [(800,mw856),(801,mw857),(802,mw654),(803,mw858),(805,mw669),(806,mw859),(807,mw860),(813,mw654),(814,mw861),(815,mw654),(816,mw704),(821,mw862),(823,mw701),(824,mw863),(825,mw864),(828,mw865),(829,mw688),(830,mw862),(831,mw866)]
def wb119q : List (ℤ × Form) := [(mw856,RowTable.r413.form),(mw857,RowTable.r246.form),(mw654,RowTable.r2828.form),(mw858,RowTable.r2829.form),(mw669,RowTable.r1292.form),(mw859,RowTable.r2830.form),(mw860,RowTable.r1072.form),(mw654,RowTable.r1105.form),(mw861,RowTable.r1065.form),(mw654,RowTable.r1150.form),(mw704,RowTable.r432.form),(mw862,RowTable.r436.form),(mw701,RowTable.r15.form),(mw863,RowTable.r1096.form),(mw864,RowTable.r281.form),(mw865,RowTable.r205.form),(mw688,RowTable.r477.form),(mw862,RowTable.r53.form),(mw866,RowTable.r429.form)]
theorem wb119_scan_common : scanOk common rows.toList 0 wb119 wb119q = true := by decide +kernel
theorem wb119_valid_common : valid rows common wb119 = true := (scan_valid_pairs rows common wb119 wb119q wb119_scan_common).1
theorem wb119q_eq : pairs rows wb119 = wb119q := (scan_valid_pairs rows common wb119 wb119q wb119_scan_common).2
def wb120 : Weights := [(832,mw867),(834,mw725),(835,mw868),(838,mw847),(839,mw665),(841,mw869),(843,mw870),(845,mw676),(847,mw656),(848,mw871),(852,mw849),(853,mw872),(854,mw719),(855,mw788),(857,mw873),(860,mw874),(861,mw701)]
def wb120q : List (ℤ × Form) := [(mw867,RowTable.r364.form),(mw725,RowTable.r119.form),(mw868,RowTable.r2836.form),(mw847,RowTable.r86.form),(mw665,RowTable.r1070.form),(mw869,RowTable.r156.form),(mw870,RowTable.r1066.form),(mw676,RowTable.r1841.form),(mw656,RowTable.r1157.form),(mw871,RowTable.r1962.form),(mw849,RowTable.r2840.form),(mw872,RowTable.r1091.form),(mw719,RowTable.r2841.form),(mw788,RowTable.r40.form),(mw873,RowTable.r1252.form),(mw874,RowTable.r332.form),(mw701,RowTable.r1300.form)]
theorem wb120_scan_common : scanOk common rows.toList 0 wb120 wb120q = true := by decide +kernel
theorem wb120_valid_common : valid rows common wb120 = true := (scan_valid_pairs rows common wb120 wb120q wb120_scan_common).1
theorem wb120q_eq : pairs rows wb120 = wb120q := (scan_valid_pairs rows common wb120 wb120q wb120_scan_common).2
def wb121 : Weights := [(869,mw875),(870,mw808),(871,mw778),(873,mw876),(875,mw877),(876,mw730),(879,mw810),(881,mw659),(882,mw821),(885,mw878),(887,mw879),(889,mw880),(890,mw775),(893,mw777)]
def wb121q : List (ℤ × Form) := [(mw875,RowTable.r1869.form),(mw808,RowTable.r2847.form),(mw778,RowTable.r2848.form),(mw876,RowTable.r1085.form),(mw877,RowTable.r1330.form),(mw730,RowTable.r2849.form),(mw810,RowTable.r2851.form),(mw659,RowTable.r2853.form),(mw821,RowTable.r88.form),(mw878,RowTable.r1355.form),(mw879,RowTable.r1840.form),(mw880,RowTable.r1144.form),(mw775,RowTable.r398.form),(mw777,RowTable.r2855.form)]
theorem wb121_scan_common : scanOk common rows.toList 0 wb121 wb121q = true := by decide +kernel
theorem wb121_valid_common : valid rows common wb121 = true := (scan_valid_pairs rows common wb121 wb121q wb121_scan_common).1
theorem wb121q_eq : pairs rows wb121 = wb121q := (scan_valid_pairs rows common wb121 wb121q wb121_scan_common).2
def wb122 : Weights := [(896,mw723),(899,mw881),(900,mw673),(902,mw831),(907,mw826),(909,mw665),(912,mw882),(913,mw883),(916,mw768),(917,mw763),(922,mw717),(923,mw654),(924,mw884),(927,mw885)]
def wb122q : List (ℤ × Form) := [(mw723,RowTable.r1214.form),(mw881,RowTable.r144.form),(mw673,RowTable.r465.form),(mw831,RowTable.r1856.form),(mw826,RowTable.r1957.form),(mw665,RowTable.r106.form),(mw882,RowTable.r254.form),(mw883,RowTable.r282.form),(mw768,RowTable.r470.form),(mw763,RowTable.r1164.form),(mw717,RowTable.r2862.form),(mw654,RowTable.r408.form),(mw884,RowTable.r1206.form),(mw885,RowTable.r316.form)]
theorem wb122_scan_common : scanOk common rows.toList 0 wb122 wb122q = true := by decide +kernel
theorem wb122_valid_common : valid rows common wb122 = true := (scan_valid_pairs rows common wb122 wb122q wb122_scan_common).1
theorem wb122q_eq : pairs rows wb122 = wb122q := (scan_valid_pairs rows common wb122 wb122q wb122_scan_common).2
def wb123 : Weights := [(928,mw786),(930,mw886),(935,mw887),(936,mw775),(938,mw888),(939,mw889),(940,mw890),(943,mw726),(948,mw891),(950,mw673),(951,mw654),(952,mw666)]
def wb123q : List (ℤ × Form) := [(mw786,RowTable.r72.form),(mw886,RowTable.r411.form),(mw887,RowTable.r2000.form),(mw775,RowTable.r255.form),(mw888,RowTable.r351.form),(mw889,RowTable.r2864.form),(mw890,RowTable.r1863.form),(mw726,RowTable.r455.form),(mw891,RowTable.r1053.form),(mw673,RowTable.r409.form),(mw654,RowTable.r1110.form),(mw666,RowTable.r1949.form)]
theorem wb123_scan_common : scanOk common rows.toList 0 wb123 wb123q = true := by decide +kernel
theorem wb123_valid_common : valid rows common wb123 = true := (scan_valid_pairs rows common wb123 wb123q wb123_scan_common).1
theorem wb123q_eq : pairs rows wb123 = wb123q := (scan_valid_pairs rows common wb123 wb123q wb123_scan_common).2
def wb124 : Weights := [(961,mw679),(963,mw665),(967,mw659),(969,mw892),(970,mw720),(971,mw679),(973,mw696),(977,mw800),(981,mw679),(982,mw893),(984,mw656),(986,mw894),(987,mw701)]
def wb124q : List (ℤ × Form) := [(mw679,RowTable.r1244.form),(mw665,RowTable.r1932.form),(mw659,RowTable.r2870.form),(mw892,RowTable.r139.form),(mw720,RowTable.r1182.form),(mw679,RowTable.r1114.form),(mw696,RowTable.r1080.form),(mw800,RowTable.r1961.form),(mw679,RowTable.r2874.form),(mw893,RowTable.r1092.form),(mw656,RowTable.r2875.form),(mw894,RowTable.r51.form),(mw701,RowTable.r2876.form)]
theorem wb124_scan_common : scanOk common rows.toList 0 wb124 wb124q = true := by decide +kernel
theorem wb124_valid_common : valid rows common wb124 = true := (scan_valid_pairs rows common wb124 wb124q wb124_scan_common).1
theorem wb124q_eq : pairs rows wb124 = wb124q := (scan_valid_pairs rows common wb124 wb124q wb124_scan_common).2
def wb125 : Weights := [(994,mw895),(995,mw792),(996,mw673),(997,mw896),(1005,mw897),(1006,mw679),(1007,mw810),(1010,mw898),(1018,mw706),(1019,mw899),(1020,mw844),(1021,mw743),(1023,mw900)]
def wb125q : List (ℤ × Form) := [(mw895,RowTable.r1228.form),(mw792,RowTable.r192.form),(mw673,RowTable.r334.form),(mw896,RowTable.r173.form),(mw897,RowTable.r1881.form),(mw679,RowTable.r2882.form),(mw810,RowTable.r2883.form),(mw898,RowTable.r438.form),(mw706,RowTable.r1240.form),(mw899,RowTable.r2884.form),(mw844,RowTable.r340.form),(mw743,RowTable.r71.form),(mw900,RowTable.r187.form)]
theorem wb125_scan_common : scanOk common rows.toList 0 wb125 wb125q = true := by decide +kernel
theorem wb125_valid_common : valid rows common wb125 = true := (scan_valid_pairs rows common wb125 wb125q wb125_scan_common).1
theorem wb125q_eq : pairs rows wb125 = wb125q := (scan_valid_pairs rows common wb125 wb125q wb125_scan_common).2
def wb126 : Weights := [(1056,mw908),(1057,mw909),(1060,mw910),(1061,mw654),(1065,mw654),(1067,mw911),(1069,mw672),(1071,mw912),(1077,mw855),(1078,mw813),(1081,mw913),(1082,mw914)]
def wb126q : List (ℤ × Form) := [(mw908,RowTable.r386.form),(mw909,RowTable.r2893.form),(mw910,RowTable.r1899.form),(mw654,RowTable.r1988.form),(mw654,RowTable.r1067.form),(mw911,RowTable.r1146.form),(mw672,RowTable.r476.form),(mw912,RowTable.r2897.form),(mw855,RowTable.r260.form),(mw813,RowTable.r320.form),(mw913,RowTable.r155.form),(mw914,RowTable.r1077.form)]
theorem wb126_scan_common : scanOk common rows.toList 0 wb126 wb126q = true := by decide +kernel
theorem wb126_valid_common : valid rows common wb126 = true := (scan_valid_pairs rows common wb126 wb126q wb126_scan_common).1
theorem wb126q_eq : pairs rows wb126 = wb126q := (scan_valid_pairs rows common wb126 wb126q wb126_scan_common).2
def wb127 : Weights := [(1088,mw807),(1093,mw754),(1095,mw915),(1097,mw750),(1098,mw916),(1099,mw917),(1102,mw918),(1103,mw919),(1107,mw920),(1110,mw679),(1111,mw659),(1113,mw917),(1114,mw921),(1115,mw734),(1116,mw788)]
def wb127q : List (ℤ × Form) := [(mw807,RowTable.r230.form),(mw754,RowTable.r2903.form),(mw915,RowTable.r1980.form),(mw750,RowTable.r2905.form),(mw916,RowTable.r2906.form),(mw917,RowTable.r341.form),(mw918,RowTable.r1998.form),(mw919,RowTable.r2908.form),(mw920,RowTable.r52.form),(mw679,RowTable.r1238.form),(mw659,RowTable.r2910.form),(mw917,RowTable.r133.form),(mw921,RowTable.r115.form),(mw734,RowTable.r1166.form),(mw788,RowTable.r33.form)]
theorem wb127_scan_common : scanOk common rows.toList 0 wb127 wb127q = true := by decide +kernel
theorem wb127_valid_common : valid rows common wb127 = true := (scan_valid_pairs rows common wb127 wb127q wb127_scan_common).1
theorem wb127q_eq : pairs rows wb127 = wb127q := (scan_valid_pairs rows common wb127 wb127q wb127_scan_common).2
def wb128 : Weights := [(1121,mw656),(1124,mw922),(1127,mw679),(1129,mw714),(1130,mw654),(1131,mw923),(1133,mw654),(1135,mw775),(1137,mw924),(1138,mw859),(1142,mw925),(1143,mw926),(1144,mw927),(1145,mw708),(1150,mw928)]
def wb128q : List (ℤ × Form) := [(mw656,RowTable.r2914.form),(mw922,RowTable.r1099.form),(mw679,RowTable.r1833.form),(mw714,RowTable.r1316.form),(mw654,RowTable.r1306.form),(mw923,RowTable.r1897.form),(mw654,RowTable.r2917.form),(mw775,RowTable.r105.form),(mw924,RowTable.r90.form),(mw859,RowTable.r2919.form),(mw925,RowTable.r480.form),(mw926,RowTable.r77.form),(mw927,RowTable.r1231.form),(mw708,RowTable.r1142.form),(mw928,RowTable.r1900.form)]
theorem wb128_scan_common : scanOk common rows.toList 0 wb128 wb128q = true := by decide +kernel
theorem wb128_valid_common : valid rows common wb128 = true := (scan_valid_pairs rows common wb128 wb128q wb128_scan_common).1
theorem wb128q_eq : pairs rows wb128 = wb128q := (scan_valid_pairs rows common wb128 wb128q wb128_scan_common).2
def wb129 : Weights := [(1153,mw929),(1156,mw669),(1158,mw806),(1159,mw930),(1161,mw764),(1164,mw706),(1168,mw703),(1169,mw931),(1170,mw850),(1172,mw676),(1174,mw656),(1175,mw932),(1176,mw933),(1178,mw934),(1179,mw747),(1180,mw655)]
def wb129q : List (ℤ × Form) := [(mw929,RowTable.r93.form),(mw669,RowTable.r2018.form),(mw806,RowTable.r2923.form),(mw930,RowTable.r1097.form),(mw764,RowTable.r1282.form),(mw706,RowTable.r1834.form),(mw703,RowTable.r1226.form),(mw931,RowTable.r199.form),(mw850,RowTable.r1076.form),(mw676,RowTable.r1842.form),(mw656,RowTable.r2924.form),(mw932,RowTable.r1901.form),(mw933,RowTable.r103.form),(mw934,RowTable.r2.form),(mw747,RowTable.r235.form),(mw655,RowTable.r1280.form)]
theorem wb129_scan_common : scanOk common rows.toList 0 wb129 wb129q = true := by decide +kernel
theorem wb129_valid_common : valid rows common wb129 = true := (scan_valid_pairs rows common wb129 wb129q wb129_scan_common).1
theorem wb129q_eq : pairs rows wb129 = wb129q := (scan_valid_pairs rows common wb129 wb129q wb129_scan_common).2
def wb130 : Weights := [(1184,mw879),(1185,mw659),(1186,mw900),(1187,mw875),(1188,mw712),(1191,mw935),(1192,mw729),(1193,mw936),(1194,mw757),(1195,mw937),(1196,mw732),(1197,mw679),(1201,mw938),(1209,mw939),(1210,mw940),(1212,mw941),(1213,mw942),(1214,mw943),(1215,mw944)]
def wb130q : List (ℤ × Form) := [(mw879,RowTable.r1843.form),(mw659,RowTable.r1906.form),(mw900,RowTable.r161.form),(mw875,RowTable.r2001.form),(mw712,RowTable.r2925.form),(mw935,RowTable.r87.form),(mw729,RowTable.r1086.form),(mw936,RowTable.r42.form),(mw757,RowTable.r13.form),(mw937,RowTable.r1351.form),(mw732,RowTable.r344.form),(mw679,RowTable.r1832.form),(mw938,RowTable.r2927.form),(mw939,RowTable.r2931.form),(mw940,RowTable.r2932.form),(mw941,RowTable.r2934.form),(mw942,RowTable.r2935.form),(mw943,RowTable.r2936.form),(mw944,RowTable.r2937.form)]
theorem wb130_scan_common : scanOk common rows.toList 0 wb130 wb130q = true := by decide +kernel
theorem wb130_valid_common : valid rows common wb130 = true := (scan_valid_pairs rows common wb130 wb130q wb130_scan_common).1
theorem wb130q_eq : pairs rows wb130 = wb130q := (scan_valid_pairs rows common wb130 wb130q wb130_scan_common).2
def wb131 : Weights := [(1216,mw945),(1218,mw946),(1219,mw947),(1220,mw948),(1221,mw939),(1223,mw949),(1224,mw950),(1225,mw951),(1229,mw952),(1230,mw953),(1231,mw954),(1233,mw955),(1235,mw956),(1237,mw957),(1238,mw939),(1240,mw952),(1241,mw953),(1242,mw954),(1245,mw958)]
def wb131q : List (ℤ × Form) := [(mw945,RowTable.r2938.form),(mw946,RowTable.r2940.form),(mw947,RowTable.r2941.form),(mw948,RowTable.r2942.form),(mw939,RowTable.r2943.form),(mw949,RowTable.r2945.form),(mw950,RowTable.r2946.form),(mw951,RowTable.r2947.form),(mw952,RowTable.r2951.form),(mw953,RowTable.r2952.form),(mw954,RowTable.r2953.form),(mw955,RowTable.r2955.form),(mw956,RowTable.r2957.form),(mw957,RowTable.r2959.form),(mw939,RowTable.r2960.form),(mw952,RowTable.r2962.form),(mw953,RowTable.r2963.form),(mw954,RowTable.r2964.form),(mw958,RowTable.r2967.form)]
theorem wb131_scan_common : scanOk common rows.toList 0 wb131 wb131q = true := by decide +kernel
theorem wb131_valid_common : valid rows common wb131 = true := (scan_valid_pairs rows common wb131 wb131q wb131_scan_common).1
theorem wb131q_eq : pairs rows wb131 = wb131q := (scan_valid_pairs rows common wb131 wb131q wb131_scan_common).2
def wb132 : Weights := [(1248,mw959),(1251,mw958),(1254,mw959),(1255,mw939),(1256,mw958),(1259,mw959),(1260,mw960),(1261,mw961),(1262,mw962),(1264,mw659),(1266,mw963),(1268,mw964),(1269,mw965),(1271,mw966),(1272,mw967),(1273,mw659),(1275,mw963),(1276,mw968)]
def wb132q : List (ℤ × Form) := [(mw959,RowTable.r2970.form),(mw958,RowTable.r2973.form),(mw959,RowTable.r2976.form),(mw939,RowTable.r2977.form),(mw958,RowTable.r2978.form),(mw959,RowTable.r2981.form),(mw960,RowTable.r2982.form),(mw961,RowTable.r2983.form),(mw962,RowTable.r2984.form),(mw659,RowTable.r2986.form),(mw963,RowTable.r2988.form),(mw964,RowTable.r2990.form),(mw965,RowTable.r2991.form),(mw966,RowTable.r2993.form),(mw967,RowTable.r2994.form),(mw659,RowTable.r2995.form),(mw963,RowTable.r2997.form),(mw968,RowTable.r2998.form)]
theorem wb132_scan_common : scanOk common rows.toList 0 wb132 wb132q = true := by decide +kernel
theorem wb132_valid_common : valid rows common wb132 = true := (scan_valid_pairs rows common wb132 wb132q wb132_scan_common).1
theorem wb132q_eq : pairs rows wb132 = wb132q := (scan_valid_pairs rows common wb132 wb132q wb132_scan_common).2
def wb133 : Weights := [(1280,mw969),(1281,mw970),(1283,mw971),(1284,mw972),(1285,mw968),(1289,mw969),(1290,mw970),(1292,mw971),(1293,mw972),(1294,mw973),(1297,mw974),(1298,mw975),(1301,mw976),(1306,mw977),(1307,mw978),(1309,mw979)]
def wb133q : List (ℤ × Form) := [(mw969,RowTable.r3002.form),(mw970,RowTable.r3003.form),(mw971,RowTable.r3005.form),(mw972,RowTable.r3006.form),(mw968,RowTable.r3007.form),(mw969,RowTable.r3011.form),(mw970,RowTable.r3012.form),(mw971,RowTable.r3014.form),(mw972,RowTable.r3015.form),(mw973,RowTable.r3016.form),(mw974,RowTable.r3019.form),(mw975,RowTable.r3020.form),(mw976,RowTable.r3023.form),(mw977,RowTable.r3028.form),(mw978,RowTable.r3029.form),(mw979,RowTable.r3031.form)]
theorem wb133_scan_common : scanOk common rows.toList 0 wb133 wb133q = true := by decide +kernel
theorem wb133_valid_common : valid rows common wb133 = true := (scan_valid_pairs rows common wb133 wb133q wb133_scan_common).1
theorem wb133q_eq : pairs rows wb133 = wb133q := (scan_valid_pairs rows common wb133 wb133q wb133_scan_common).2
def wb134 : Weights := [(1315,mw977),(1316,mw978),(1318,mw979),(1320,mw980),(1323,mw977),(1324,mw978),(1326,mw979),(1332,mw977),(1333,mw978),(1335,mw979),(1341,mw977),(1342,mw978)]
def wb134q : List (ℤ × Form) := [(mw977,RowTable.r3036.form),(mw978,RowTable.r3037.form),(mw979,RowTable.r3039.form),(mw980,RowTable.r3041.form),(mw977,RowTable.r3043.form),(mw978,RowTable.r636.form),(mw979,RowTable.r3045.form),(mw977,RowTable.r3050.form),(mw978,RowTable.r643.form),(mw979,RowTable.r3052.form),(mw977,RowTable.r3057.form),(mw978,RowTable.r650.form)]
theorem wb134_scan_common : scanOk common rows.toList 0 wb134 wb134q = true := by decide +kernel
theorem wb134_valid_common : valid rows common wb134 = true := (scan_valid_pairs rows common wb134 wb134q wb134_scan_common).1
theorem wb134q_eq : pairs rows wb134 = wb134q := (scan_valid_pairs rows common wb134 wb134q wb134_scan_common).2
def wb135 : Weights := [(1344,mw979),(1346,mw980),(1349,mw977),(1350,mw978),(1352,mw979),(1354,mw981),(1358,mw982),(1359,mw983),(1360,mw984),(1361,mw985),(1362,mw981),(1366,mw982),(1367,mw983),(1368,mw984),(1369,mw985),(1370,mw973),(1373,mw974),(1374,mw975)]
def wb135q : List (ℤ × Form) := [(mw979,RowTable.r3059.form),(mw980,RowTable.r3061.form),(mw977,RowTable.r3063.form),(mw978,RowTable.r657.form),(mw979,RowTable.r3065.form),(mw981,RowTable.r3067.form),(mw982,RowTable.r3070.form),(mw983,RowTable.r663.form),(mw984,RowTable.r3071.form),(mw985,RowTable.r3072.form),(mw981,RowTable.r3073.form),(mw982,RowTable.r3076.form),(mw983,RowTable.r669.form),(mw984,RowTable.r3077.form),(mw985,RowTable.r3078.form),(mw973,RowTable.r3079.form),(mw974,RowTable.r3081.form),(mw975,RowTable.r3082.form)]
theorem wb135_scan_common : scanOk common rows.toList 0 wb135 wb135q = true := by decide +kernel
theorem wb135_valid_common : valid rows common wb135 = true := (scan_valid_pairs rows common wb135 wb135q wb135_scan_common).1
theorem wb135q_eq : pairs rows wb135 = wb135q := (scan_valid_pairs rows common wb135 wb135q wb135_scan_common).2
def wb136 : Weights := [(1376,mw976),(1381,mw986),(1382,mw987),(1383,mw988),(1384,mw989),(1389,mw986),(1390,mw987),(1391,mw988),(1392,mw989),(1393,mw990),(1395,mw991),(1396,mw992),(1397,mw993),(1398,mw994),(1399,mw995),(1400,mw996),(1403,mw997),(1404,mw998),(1406,mw999),(1407,mw1000)]
def wb136q : List (ℤ × Form) := [(mw976,RowTable.r3084.form),(mw986,RowTable.r3088.form),(mw987,RowTable.r3089.form),(mw988,RowTable.r3090.form),(mw989,RowTable.r3091.form),(mw986,RowTable.r3095.form),(mw987,RowTable.r3096.form),(mw988,RowTable.r3097.form),(mw989,RowTable.r3098.form),(mw990,RowTable.r3099.form),(mw991,RowTable.r3100.form),(mw992,RowTable.r3101.form),(mw993,RowTable.r3102.form),(mw994,RowTable.r3103.form),(mw995,RowTable.r3104.form),(mw996,RowTable.r3105.form),(mw997,RowTable.r3107.form),(mw998,RowTable.r3108.form),(mw999,RowTable.r3110.form),(mw1000,RowTable.r3111.form)]
theorem wb136_scan_common : scanOk common rows.toList 0 wb136 wb136q = true := by decide +kernel
theorem wb136_valid_common : valid rows common wb136 = true := (scan_valid_pairs rows common wb136 wb136q wb136_scan_common).1
theorem wb136q_eq : pairs rows wb136 = wb136q := (scan_valid_pairs rows common wb136 wb136q wb136_scan_common).2
def wb137 : Weights := [(1408,mw996),(1411,mw997),(1412,mw998),(1414,mw999),(1415,mw1000),(1416,mw1001),(1418,mw1002),(1419,mw1003),(1420,mw1004),(1421,mw1005),(1423,mw996),(1425,mw659),(1429,mw1006),(1431,mw1007),(1432,mw996),(1434,mw659),(1438,mw1006)]
def wb137q : List (ℤ × Form) := [(mw996,RowTable.r3112.form),(mw997,RowTable.r3114.form),(mw998,RowTable.r3115.form),(mw999,RowTable.r3117.form),(mw1000,RowTable.r3118.form),(mw1001,RowTable.r3119.form),(mw1002,RowTable.r3120.form),(mw1003,RowTable.r3121.form),(mw1004,RowTable.r3122.form),(mw1005,RowTable.r3123.form),(mw996,RowTable.r3125.form),(mw659,RowTable.r718.form),(mw1006,RowTable.r3130.form),(mw1007,RowTable.r3132.form),(mw996,RowTable.r3133.form),(mw659,RowTable.r725.form),(mw1006,RowTable.r3138.form)]
theorem wb137_scan_common : scanOk common rows.toList 0 wb137 wb137q = true := by decide +kernel
theorem wb137_valid_common : valid rows common wb137 = true := (scan_valid_pairs rows common wb137 wb137q wb137_scan_common).1
theorem wb137q_eq : pairs rows wb137 = wb137q := (scan_valid_pairs rows common wb137 wb137q wb137_scan_common).2
def wb138 : Weights := [(1440,mw1007),(1441,mw1008),(1444,mw831),(1446,mw1009),(1448,mw1010),(1449,mw962),(1451,mw659),(1455,mw963),(1459,mw964),(1460,mw965),(1464,mw966),(1467,mw967),(1468,mw659)]
def wb138q : List (ℤ × Form) := [(mw1007,RowTable.r3140.form),(mw1008,RowTable.r3141.form),(mw831,RowTable.r3143.form),(mw1009,RowTable.r3145.form),(mw1010,RowTable.r3147.form),(mw962,RowTable.r3148.form),(mw659,RowTable.r739.form),(mw963,RowTable.r3153.form),(mw964,RowTable.r3156.form),(mw965,RowTable.r746.form),(mw966,RowTable.r3160.form),(mw967,RowTable.r3162.form),(mw659,RowTable.r3163.form)]
theorem wb138_scan_common : scanOk common rows.toList 0 wb138 wb138q = true := by decide +kernel
theorem wb138_valid_common : valid rows common wb138 = true := (scan_valid_pairs rows common wb138 wb138q wb138_scan_common).1
theorem wb138q_eq : pairs rows wb138 = wb138q := (scan_valid_pairs rows common wb138 wb138q wb138_scan_common).2
def wb139 : Weights := [(1472,mw963),(1475,mw962),(1477,mw659),(1481,mw963),(1485,mw964),(1486,mw965),(1490,mw966),(1493,mw967),(1494,mw659),(1498,mw963),(1502,mw1011),(1503,mw1012)]
def wb139q : List (ℤ × Form) := [(mw963,RowTable.r3167.form),(mw962,RowTable.r3169.form),(mw659,RowTable.r3171.form),(mw963,RowTable.r3175.form),(mw964,RowTable.r3179.form),(mw965,RowTable.r3180.form),(mw966,RowTable.r3184.form),(mw967,RowTable.r3187.form),(mw659,RowTable.r3188.form),(mw963,RowTable.r3192.form),(mw1011,RowTable.r3196.form),(mw1012,RowTable.r3197.form)]
theorem wb139_scan_common : scanOk common rows.toList 0 wb139 wb139q = true := by decide +kernel
theorem wb139_valid_common : valid rows common wb139 = true := (scan_valid_pairs rows common wb139 wb139q wb139_scan_common).1
theorem wb139q_eq : pairs rows wb139 = wb139q := (scan_valid_pairs rows common wb139 wb139q wb139_scan_common).2
def wb140 : Weights := [(1505,mw1013),(1507,mw1014),(1508,mw1015),(1510,mw1016),(1511,mw1017),(1513,mw1018),(1515,mw1014),(1516,mw1019),(1517,mw1020),(1520,mw831),(1522,mw1021),(1523,mw1022),(1524,mw962),(1526,mw659),(1531,mw963),(1533,mw964),(1534,mw965)]
def wb140q : List (ℤ × Form) := [(mw1013,RowTable.r3199.form),(mw1014,RowTable.r3201.form),(mw1015,RowTable.r3202.form),(mw1016,RowTable.r3204.form),(mw1017,RowTable.r3205.form),(mw1018,RowTable.r3207.form),(mw1014,RowTable.r3209.form),(mw1019,RowTable.r3210.form),(mw1020,RowTable.r3211.form),(mw831,RowTable.r3214.form),(mw1021,RowTable.r3216.form),(mw1022,RowTable.r3217.form),(mw962,RowTable.r3218.form),(mw659,RowTable.r3220.form),(mw963,RowTable.r3225.form),(mw964,RowTable.r3227.form),(mw965,RowTable.r3228.form)]
theorem wb140_scan_common : scanOk common rows.toList 0 wb140 wb140q = true := by decide +kernel
theorem wb140_valid_common : valid rows common wb140 = true := (scan_valid_pairs rows common wb140 wb140q wb140_scan_common).1
theorem wb140q_eq : pairs rows wb140 = wb140q := (scan_valid_pairs rows common wb140 wb140q wb140_scan_common).2
def wb141 : Weights := [(1539,mw966),(1540,mw967),(1541,mw659),(1546,mw963),(1547,mw962),(1550,mw1023),(1551,mw1024),(1553,mw1025),(1556,mw1026),(1559,mw1027),(1561,mw1028),(1563,mw967),(1565,mw1023),(1566,mw1024)]
def wb141q : List (ℤ × Form) := [(mw966,RowTable.r3233.form),(mw967,RowTable.r3234.form),(mw659,RowTable.r3235.form),(mw963,RowTable.r3240.form),(mw962,RowTable.r3241.form),(mw1023,RowTable.r3244.form),(mw1024,RowTable.r3245.form),(mw1025,RowTable.r3247.form),(mw1026,RowTable.r3250.form),(mw1027,RowTable.r3253.form),(mw1028,RowTable.r3255.form),(mw967,RowTable.r3257.form),(mw1023,RowTable.r3259.form),(mw1024,RowTable.r3260.form)]
theorem wb141_scan_common : scanOk common rows.toList 0 wb141 wb141q = true := by decide +kernel
theorem wb141_valid_common : valid rows common wb141 = true := (scan_valid_pairs rows common wb141 wb141q wb141_scan_common).1
theorem wb141q_eq : pairs rows wb141 = wb141q := (scan_valid_pairs rows common wb141 wb141q wb141_scan_common).2
def wb142 : Weights := [(1568,mw1025),(1571,mw1029),(1574,mw1030),(1575,mw1031),(1577,mw1032),(1578,mw1033),(1580,mw1034),(1583,mw1035),(1584,mw1031),(1586,mw1036),(1587,mw1037),(1588,mw1038),(1591,mw1039),(1592,mw1040),(1594,mw1041),(1595,mw1042),(1597,mw1043)]
def wb142q : List (ℤ × Form) := [(mw1025,RowTable.r3262.form),(mw1029,RowTable.r3265.form),(mw1030,RowTable.r3268.form),(mw1031,RowTable.r3269.form),(mw1032,RowTable.r3271.form),(mw1033,RowTable.r3272.form),(mw1034,RowTable.r3274.form),(mw1035,RowTable.r3277.form),(mw1031,RowTable.r3278.form),(mw1036,RowTable.r3280.form),(mw1037,RowTable.r3281.form),(mw1038,RowTable.r3282.form),(mw1039,RowTable.r3285.form),(mw1040,RowTable.r3286.form),(mw1041,RowTable.r3288.form),(mw1042,RowTable.r3289.form),(mw1043,RowTable.r3291.form)]
theorem wb142_scan_common : scanOk common rows.toList 0 wb142 wb142q = true := by decide +kernel
theorem wb142_valid_common : valid rows common wb142 = true := (scan_valid_pairs rows common wb142 wb142q wb142_scan_common).1
theorem wb142q_eq : pairs rows wb142 = wb142q := (scan_valid_pairs rows common wb142 wb142q wb142_scan_common).2
def wb143 : Weights := [(1600,mw1044),(1601,mw1045),(1602,mw1046),(1604,mw1047),(1606,mw1048),(1609,mw1049),(1610,mw1050),(1611,mw1051),(1613,mw1052),(1614,mw1053),(1617,mw1054),(1618,mw1055),(1619,mw1056),(1621,mw1057),(1623,mw1029),(1626,mw1030),(1627,mw1031),(1628,mw1058),(1629,mw1059)]
def wb143q : List (ℤ × Form) := [(mw1044,RowTable.r3294.form),(mw1045,RowTable.r3295.form),(mw1046,RowTable.r3296.form),(mw1047,RowTable.r3298.form),(mw1048,RowTable.r3300.form),(mw1049,RowTable.r3303.form),(mw1050,RowTable.r3304.form),(mw1051,RowTable.r3305.form),(mw1052,RowTable.r3307.form),(mw1053,RowTable.r3308.form),(mw1054,RowTable.r3311.form),(mw1055,RowTable.r3312.form),(mw1056,RowTable.r3313.form),(mw1057,RowTable.r3315.form),(mw1029,RowTable.r3317.form),(mw1030,RowTable.r3320.form),(mw1031,RowTable.r3321.form),(mw1058,RowTable.r3322.form),(mw1059,RowTable.r3323.form)]
theorem wb143_scan_common : scanOk common rows.toList 0 wb143 wb143q = true := by decide +kernel
theorem wb143_valid_common : valid rows common wb143 = true := (scan_valid_pairs rows common wb143 wb143q wb143_scan_common).1
theorem wb143q_eq : pairs rows wb143 = wb143q := (scan_valid_pairs rows common wb143 wb143q wb143_scan_common).2
def wb144 : Weights := [(1632,mw1034),(1635,mw1035),(1636,mw1031),(1637,mw1060),(1638,mw1061),(1640,mw1038),(1643,mw1039),(1644,mw1040),(1645,mw1062),(1646,mw1063),(1648,mw939),(1649,mw1064),(1652,mw1065),(1653,mw1066),(1656,mw1067),(1657,mw1068),(1658,mw1069),(1661,mw1070),(1662,mw1071)]
def wb144q : List (ℤ × Form) := [(mw1034,RowTable.r3326.form),(mw1035,RowTable.r3329.form),(mw1031,RowTable.r3330.form),(mw1060,RowTable.r3331.form),(mw1061,RowTable.r3332.form),(mw1038,RowTable.r3334.form),(mw1039,RowTable.r3337.form),(mw1040,RowTable.r3338.form),(mw1062,RowTable.r3339.form),(mw1063,RowTable.r3340.form),(mw939,RowTable.r3342.form),(mw1064,RowTable.r3343.form),(mw1065,RowTable.r3346.form),(mw1066,RowTable.r3347.form),(mw1067,RowTable.r3350.form),(mw1068,RowTable.r3351.form),(mw1069,RowTable.r3352.form),(mw1070,RowTable.r3355.form),(mw1071,RowTable.r3356.form)]
theorem wb144_scan_common : scanOk common rows.toList 0 wb144 wb144q = true := by decide +kernel
theorem wb144_valid_common : valid rows common wb144 = true := (scan_valid_pairs rows common wb144 wb144q wb144_scan_common).1
theorem wb144q_eq : pairs rows wb144 = wb144q := (scan_valid_pairs rows common wb144 wb144q wb144_scan_common).2
def wb145 : Weights := [(1665,mw1072),(1666,mw939),(1668,mw1073),(1669,mw1074),(1670,mw1075),(1673,mw1076),(1674,mw1077),(1677,mw1078),(1678,mw1079),(1681,mw1080),(1682,mw1081),(1684,mw1016),(1686,mw1082),(1687,mw1083),(1690,mw1084),(1691,mw1085),(1692,mw1086),(1694,mw1087),(1695,mw1088)]
def wb145q : List (ℤ × Form) := [(mw1072,RowTable.r3359.form),(mw939,RowTable.r3360.form),(mw1073,RowTable.r3362.form),(mw1074,RowTable.r3363.form),(mw1075,RowTable.r3364.form),(mw1076,RowTable.r3367.form),(mw1077,RowTable.r3368.form),(mw1078,RowTable.r3371.form),(mw1079,RowTable.r3372.form),(mw1080,RowTable.r3375.form),(mw1081,RowTable.r3376.form),(mw1016,RowTable.r3378.form),(mw1082,RowTable.r3380.form),(mw1083,RowTable.r3381.form),(mw1084,RowTable.r3384.form),(mw1085,RowTable.r3385.form),(mw1086,RowTable.r3386.form),(mw1087,RowTable.r3388.form),(mw1088,RowTable.r3389.form)]
theorem wb145_scan_common : scanOk common rows.toList 0 wb145 wb145q = true := by decide +kernel
theorem wb145_valid_common : valid rows common wb145 = true := (scan_valid_pairs rows common wb145 wb145q wb145_scan_common).1
theorem wb145q_eq : pairs rows wb145 = wb145q := (scan_valid_pairs rows common wb145 wb145q wb145_scan_common).2
def wb146 : Weights := [(1698,mw1089),(1699,mw1090),(1700,mw996),(1703,mw997),(1704,mw998),(1705,mw1091),(1708,mw1092),(1709,mw996),(1712,mw997),(1713,mw998),(1714,mw1091),(1717,mw1092),(1718,mw1093),(1720,mw1094),(1721,mw1095),(1722,mw1096),(1724,mw1097),(1727,mw1098)]
def wb146q : List (ℤ × Form) := [(mw1089,RowTable.r3392.form),(mw1090,RowTable.r3393.form),(mw996,RowTable.r3394.form),(mw997,RowTable.r3397.form),(mw998,RowTable.r3398.form),(mw1091,RowTable.r3399.form),(mw1092,RowTable.r3402.form),(mw996,RowTable.r3403.form),(mw997,RowTable.r3406.form),(mw998,RowTable.r3407.form),(mw1091,RowTable.r3408.form),(mw1092,RowTable.r3411.form),(mw1093,RowTable.r3412.form),(mw1094,RowTable.r3414.form),(mw1095,RowTable.r3415.form),(mw1096,RowTable.r3416.form),(mw1097,RowTable.r3418.form),(mw1098,RowTable.r3421.form)]
theorem wb146_scan_common : scanOk common rows.toList 0 wb146 wb146q = true := by decide +kernel
theorem wb146_valid_common : valid rows common wb146 = true := (scan_valid_pairs rows common wb146 wb146q wb146_scan_common).1
theorem wb146q_eq : pairs rows wb146 = wb146q := (scan_valid_pairs rows common wb146 wb146q wb146_scan_common).2
def wb147 : Weights := [(1731,mw659),(1733,mw963),(1736,mw659),(1738,mw963),(1739,mw1099),(1740,mw659),(1742,mw963),(1743,mw1100),(1747,mw1101),(1748,mw1102),(1750,mw1103),(1751,mw1104),(1752,mw1100),(1756,mw1101),(1757,mw1102),(1759,mw1103)]
def wb147q : List (ℤ × Form) := [(mw659,RowTable.r3425.form),(mw963,RowTable.r3427.form),(mw659,RowTable.r3430.form),(mw963,RowTable.r3432.form),(mw1099,RowTable.r3433.form),(mw659,RowTable.r3434.form),(mw963,RowTable.r3436.form),(mw1100,RowTable.r3437.form),(mw1101,RowTable.r3441.form),(mw1102,RowTable.r3442.form),(mw1103,RowTable.r3444.form),(mw1104,RowTable.r3445.form),(mw1100,RowTable.r3446.form),(mw1101,RowTable.r3450.form),(mw1102,RowTable.r3451.form),(mw1103,RowTable.r3453.form)]
theorem wb147_scan_common : scanOk common rows.toList 0 wb147 wb147q = true := by decide +kernel
theorem wb147_valid_common : valid rows common wb147 = true := (scan_valid_pairs rows common wb147 wb147q wb147_scan_common).1
theorem wb147q_eq : pairs rows wb147 = wb147q := (scan_valid_pairs rows common wb147 wb147q wb147_scan_common).2
def wb148 : Weights := [(1760,mw1104),(1761,mw1105),(1762,mw1106),(1765,mw1107),(1766,mw1108),(1767,mw1109),(1768,mw1110),(1773,mw977),(1774,mw978),(1776,mw979),(1782,mw977),(1783,mw978),(1785,mw979),(1787,mw1111),(1788,mw1112),(1790,mw1113),(1791,mw978)]
def wb148q : List (ℤ × Form) := [(mw1104,RowTable.r3454.form),(mw1105,RowTable.r3455.form),(mw1106,RowTable.r3456.form),(mw1107,RowTable.r3459.form),(mw1108,RowTable.r3460.form),(mw1109,RowTable.r3461.form),(mw1110,RowTable.r3462.form),(mw977,RowTable.r3467.form),(mw978,RowTable.r3468.form),(mw979,RowTable.r3470.form),(mw977,RowTable.r3476.form),(mw978,RowTable.r3477.form),(mw979,RowTable.r3479.form),(mw1111,RowTable.r3481.form),(mw1112,RowTable.r3482.form),(mw1113,RowTable.r3484.form),(mw978,RowTable.r3485.form)]
theorem wb148_scan_common : scanOk common rows.toList 0 wb148 wb148q = true := by decide +kernel
theorem wb148_valid_common : valid rows common wb148 = true := (scan_valid_pairs rows common wb148 wb148q wb148_scan_common).1
theorem wb148q_eq : pairs rows wb148 = wb148q := (scan_valid_pairs rows common wb148 wb148q wb148_scan_common).2
def wb149 : Weights := [(1793,mw654),(1799,mw977),(1800,mw978),(1802,mw979),(1808,mw977),(1809,mw978),(1811,mw979),(1813,mw1111),(1814,mw1112),(1816,mw1113),(1817,mw978),(1819,mw654),(1821,mw1114)]
def wb149q : List (ℤ × Form) := [(mw654,RowTable.r3487.form),(mw977,RowTable.r3493.form),(mw978,RowTable.r3494.form),(mw979,RowTable.r3496.form),(mw977,RowTable.r3502.form),(mw978,RowTable.r3503.form),(mw979,RowTable.r3505.form),(mw1111,RowTable.r3507.form),(mw1112,RowTable.r3508.form),(mw1113,RowTable.r3510.form),(mw978,RowTable.r3511.form),(mw654,RowTable.r3513.form),(mw1114,RowTable.r3515.form)]
theorem wb149_scan_common : scanOk common rows.toList 0 wb149 wb149q = true := by decide +kernel
theorem wb149_valid_common : valid rows common wb149 = true := (scan_valid_pairs rows common wb149 wb149q wb149_scan_common).1
theorem wb149q_eq : pairs rows wb149 = wb149q := (scan_valid_pairs rows common wb149 wb149q wb149_scan_common).2
def wb150 : Weights := [(1825,mw1115),(1826,mw1116),(1827,mw1117),(1828,mw1118),(1829,mw1114),(1833,mw1115),(1834,mw1116),(1835,mw1117),(1836,mw1118),(1837,mw1119),(1838,mw1120),(1840,mw1121),(1841,mw1122),(1843,mw1123),(1848,mw986),(1849,mw987),(1850,mw988),(1851,mw989)]
def wb150q : List (ℤ × Form) := [(mw1115,RowTable.r3518.form),(mw1116,RowTable.r3519.form),(mw1117,RowTable.r3520.form),(mw1118,RowTable.r3521.form),(mw1114,RowTable.r3522.form),(mw1115,RowTable.r1447.form),(mw1116,RowTable.r3524.form),(mw1117,RowTable.r3525.form),(mw1118,RowTable.r3526.form),(mw1119,RowTable.r3527.form),(mw1120,RowTable.r1452.form),(mw1121,RowTable.r1454.form),(mw1122,RowTable.r3528.form),(mw1123,RowTable.r3530.form),(mw986,RowTable.r1461.form),(mw987,RowTable.r3533.form),(mw988,RowTable.r3534.form),(mw989,RowTable.r1462.form)]
theorem wb150_scan_common : scanOk common rows.toList 0 wb150 wb150q = true := by decide +kernel
theorem wb150_valid_common : valid rows common wb150 = true := (scan_valid_pairs rows common wb150 wb150q wb150_scan_common).1
theorem wb150q_eq : pairs rows wb150 = wb150q := (scan_valid_pairs rows common wb150 wb150q wb150_scan_common).2
def wb151 : Weights := [(1856,mw986),(1857,mw987),(1858,mw988),(1859,mw989),(1860,mw1124),(1862,mw1125),(1863,mw1126),(1864,mw1127),(1865,mw1128),(1866,mw1129),(1867,mw1130),(1870,mw1131),(1871,mw1132),(1873,mw1133),(1874,mw1134),(1875,mw1130),(1878,mw1131),(1879,mw1132),(1881,mw1133),(1882,mw1134),(1883,mw1135),(1885,mw1136),(1886,mw1137),(1887,mw1138)]
def wb151q : List (ℤ × Form) := [(mw986,RowTable.r3538.form),(mw987,RowTable.r3539.form),(mw988,RowTable.r3540.form),(mw989,RowTable.r1468.form),(mw1124,RowTable.r3541.form),(mw1125,RowTable.r1473.form),(mw1126,RowTable.r1474.form),(mw1127,RowTable.r3542.form),(mw1128,RowTable.r3543.form),(mw1129,RowTable.r3544.form),(mw1130,RowTable.r3545.form),(mw1131,RowTable.r1480.form),(mw1132,RowTable.r1481.form),(mw1133,RowTable.r3548.form),(mw1134,RowTable.r3549.form),(mw1130,RowTable.r3550.form),(mw1131,RowTable.r1487.form),(mw1132,RowTable.r1488.form),(mw1133,RowTable.r3553.form),(mw1134,RowTable.r3554.form),(mw1135,RowTable.r3555.form),(mw1136,RowTable.r3556.form),(mw1137,RowTable.r3557.form),(mw1138,RowTable.r3558.form)]
theorem wb151_scan_common : scanOk common rows.toList 0 wb151 wb151q = true := by decide +kernel
theorem wb151_valid_common : valid rows common wb151 = true := (scan_valid_pairs rows common wb151 wb151q wb151_scan_common).1
theorem wb151q_eq : pairs rows wb151 = wb151q := (scan_valid_pairs rows common wb151 wb151q wb151_scan_common).2
def wb152 : Weights := [(1888,mw1139),(1890,mw1140),(1892,mw659),(1896,mw1141),(1898,mw1142),(1899,mw1140),(1901,mw659),(1905,mw1141),(1907,mw1142),(1908,mw1143),(1909,mw659),(1913,mw1144),(1915,mw1145)]
def wb152q : List (ℤ × Form) := [(mw1139,RowTable.r3559.form),(mw1140,RowTable.r3561.form),(mw659,RowTable.r1497.form),(mw1141,RowTable.r3564.form),(mw1142,RowTable.r3566.form),(mw1140,RowTable.r3567.form),(mw659,RowTable.r1503.form),(mw1141,RowTable.r3570.form),(mw1142,RowTable.r3572.form),(mw1143,RowTable.r3573.form),(mw659,RowTable.r1509.form),(mw1144,RowTable.r1512.form),(mw1145,RowTable.r3576.form)]
theorem wb152_scan_common : scanOk common rows.toList 0 wb152 wb152q = true := by decide +kernel
theorem wb152_valid_common : valid rows common wb152 = true := (scan_valid_pairs rows common wb152 wb152q wb152_scan_common).1
theorem wb152q_eq : pairs rows wb152 = wb152q := (scan_valid_pairs rows common wb152 wb152q wb152_scan_common).2
def wb153 : Weights := [(1920,mw831),(1922,mw963),(1929,mw831),(1931,mw963),(1934,mw1099),(1935,mw659),(1939,mw963),(1946,mw831),(1948,mw1023),(1950,mw1146)]
def wb153q : List (ℤ × Form) := [(mw831,RowTable.r3581.form),(mw963,RowTable.r3583.form),(mw831,RowTable.r3589.form),(mw963,RowTable.r3591.form),(mw1099,RowTable.r3593.form),(mw659,RowTable.r3594.form),(mw963,RowTable.r3598.form),(mw831,RowTable.r3604.form),(mw1023,RowTable.r3606.form),(mw1146,RowTable.r3608.form)]
theorem wb153_scan_common : scanOk common rows.toList 0 wb153 wb153q = true := by decide +kernel
theorem wb153_valid_common : valid rows common wb153 = true := (scan_valid_pairs rows common wb153 wb153q wb153_scan_common).1
theorem wb153q_eq : pairs rows wb153 = wb153q := (scan_valid_pairs rows common wb153 wb153q wb153_scan_common).2
def wb154 : Weights := [(1984,mw1153),(1985,mw659),(1989,mw1154),(1990,mw1155),(1995,mw831),(1997,mw1156),(1998,mw1023),(2003,mw831),(2005,mw1156),(2006,mw1023),(2007,mw1099),(2008,mw659),(2013,mw963),(2014,mw1157)]
def wb154q : List (ℤ × Form) := [(mw1153,RowTable.r3642.form),(mw659,RowTable.r3643.form),(mw1154,RowTable.r3647.form),(mw1155,RowTable.r3648.form),(mw831,RowTable.r3653.form),(mw1156,RowTable.r3655.form),(mw1023,RowTable.r3656.form),(mw831,RowTable.r3661.form),(mw1156,RowTable.r3663.form),(mw1023,RowTable.r3664.form),(mw1099,RowTable.r3665.form),(mw659,RowTable.r3666.form),(mw963,RowTable.r3671.form),(mw1157,RowTable.r3672.form)]
theorem wb154_scan_common : scanOk common rows.toList 0 wb154 wb154q = true := by decide +kernel
theorem wb154_valid_common : valid rows common wb154 = true := (scan_valid_pairs rows common wb154 wb154q wb154_scan_common).1
theorem wb154q_eq : pairs rows wb154 = wb154q := (scan_valid_pairs rows common wb154 wb154q wb154_scan_common).2
def wb155 : Weights := [(2017,mw1023),(2018,mw1024),(2020,mw1025),(2023,mw1158),(2025,mw1159),(2026,mw1160),(2028,mw1161),(2030,mw1162),(2032,mw1023),(2033,mw1024),(2035,mw1025),(2037,mw1163),(2041,mw1164),(2042,mw1165),(2044,mw1166),(2045,mw1167),(2046,mw1163)]
def wb155q : List (ℤ × Form) := [(mw1023,RowTable.r3675.form),(mw1024,RowTable.r3676.form),(mw1025,RowTable.r3678.form),(mw1158,RowTable.r3681.form),(mw1159,RowTable.r3683.form),(mw1160,RowTable.r3684.form),(mw1161,RowTable.r3686.form),(mw1162,RowTable.r3688.form),(mw1023,RowTable.r3690.form),(mw1024,RowTable.r3691.form),(mw1025,RowTable.r3693.form),(mw1163,RowTable.r3695.form),(mw1164,RowTable.r3699.form),(mw1165,RowTable.r3700.form),(mw1166,RowTable.r3702.form),(mw1167,RowTable.r3703.form),(mw1163,RowTable.r3704.form)]
theorem wb155_scan_common : scanOk common rows.toList 0 wb155 wb155q = true := by decide +kernel
theorem wb155_valid_common : valid rows common wb155 = true := (scan_valid_pairs rows common wb155 wb155q wb155_scan_common).1
theorem wb155q_eq : pairs rows wb155 = wb155q := (scan_valid_pairs rows common wb155 wb155q wb155_scan_common).2
def wb156 : Weights := [(2050,mw1164),(2051,mw1165),(2053,mw1166),(2054,mw1167),(2055,mw1168),(2056,mw1169),(2058,mw1170),(2059,mw1171),(2061,mw1172),(2062,mw1173),(2063,mw1174),(2067,mw1054),(2068,mw1055),(2069,mw1175),(2071,mw1176),(2072,mw1174),(2076,mw1054),(2077,mw1055),(2078,mw1175)]
def wb156q : List (ℤ × Form) := [(mw1164,RowTable.r3708.form),(mw1165,RowTable.r3709.form),(mw1166,RowTable.r3711.form),(mw1167,RowTable.r3712.form),(mw1168,RowTable.r3713.form),(mw1169,RowTable.r3714.form),(mw1170,RowTable.r3716.form),(mw1171,RowTable.r3717.form),(mw1172,RowTable.r3719.form),(mw1173,RowTable.r3720.form),(mw1174,RowTable.r3721.form),(mw1054,RowTable.r3725.form),(mw1055,RowTable.r3726.form),(mw1175,RowTable.r3727.form),(mw1176,RowTable.r3729.form),(mw1174,RowTable.r3730.form),(mw1054,RowTable.r3734.form),(mw1055,RowTable.r3735.form),(mw1175,RowTable.r3736.form)]
theorem wb156_scan_common : scanOk common rows.toList 0 wb156 wb156q = true := by decide +kernel
theorem wb156_valid_common : valid rows common wb156 = true := (scan_valid_pairs rows common wb156 wb156q wb156_scan_common).1
theorem wb156q_eq : pairs rows wb156 = wb156q := (scan_valid_pairs rows common wb156 wb156q wb156_scan_common).2
def wb157 : Weights := [(2080,mw1176),(2081,mw1177),(2082,mw1106),(2085,mw1178),(2086,mw1179),(2087,mw654),(2088,mw1180),(2089,mw1181),(2093,mw831),(2095,mw1182),(2096,mw1183),(2097,mw1184),(2098,mw1181),(2102,mw831),(2104,mw1182),(2105,mw1183),(2106,mw1184),(2107,mw1177),(2108,mw1106),(2111,mw1178)]
def wb157q : List (ℤ × Form) := [(mw1176,RowTable.r3738.form),(mw1177,RowTable.r3739.form),(mw1106,RowTable.r3740.form),(mw1178,RowTable.r3743.form),(mw1179,RowTable.r3744.form),(mw654,RowTable.r3745.form),(mw1180,RowTable.r3746.form),(mw1181,RowTable.r3747.form),(mw831,RowTable.r3751.form),(mw1182,RowTable.r3753.form),(mw1183,RowTable.r3754.form),(mw1184,RowTable.r3755.form),(mw1181,RowTable.r3756.form),(mw831,RowTable.r3760.form),(mw1182,RowTable.r3762.form),(mw1183,RowTable.r3763.form),(mw1184,RowTable.r3764.form),(mw1177,RowTable.r3765.form),(mw1106,RowTable.r3766.form),(mw1178,RowTable.r3769.form)]
theorem wb157_scan_common : scanOk common rows.toList 0 wb157 wb157q = true := by decide +kernel
theorem wb157_valid_common : valid rows common wb157 = true := (scan_valid_pairs rows common wb157 wb157q wb157_scan_common).1
theorem wb157q_eq : pairs rows wb157 = wb157q := (scan_valid_pairs rows common wb157 wb157q wb157_scan_common).2
def wb158 : Weights := [(2112,mw1179),(2113,mw1185),(2114,mw1186),(2115,mw939),(2116,mw1187),(2119,mw1188),(2120,mw1066),(2123,mw1189),(2124,mw1190),(2125,mw1191),(2128,mw1192),(2129,mw1193),(2132,mw1194),(2133,mw1195),(2134,mw1196),(2136,mw1197),(2137,mw1198),(2140,mw1199)]
def wb158q : List (ℤ × Form) := [(mw1179,RowTable.r3770.form),(mw1185,RowTable.r3771.form),(mw1186,RowTable.r3772.form),(mw939,RowTable.r3773.form),(mw1187,RowTable.r3774.form),(mw1188,RowTable.r3777.form),(mw1066,RowTable.r3778.form),(mw1189,RowTable.r3781.form),(mw1190,RowTable.r3782.form),(mw1191,RowTable.r3783.form),(mw1192,RowTable.r3786.form),(mw1193,RowTable.r3787.form),(mw1194,RowTable.r3790.form),(mw1195,RowTable.r3791.form),(mw1196,RowTable.r3792.form),(mw1197,RowTable.r3794.form),(mw1198,RowTable.r3795.form),(mw1199,RowTable.r3798.form)]
theorem wb158_scan_common : scanOk common rows.toList 0 wb158 wb158q = true := by decide +kernel
theorem wb158_valid_common : valid rows common wb158 = true := (scan_valid_pairs rows common wb158 wb158q wb158_scan_common).1
theorem wb158q_eq : pairs rows wb158 = wb158q := (scan_valid_pairs rows common wb158 wb158q wb158_scan_common).2
def wb159 : Weights := [(2144,mw1200),(2145,mw1201),(2148,mw1202),(2149,mw1203),(2153,mw1200),(2154,mw1201),(2157,mw1202),(2158,mw1203),(2159,mw1204),(2161,mw1205),(2162,mw1206),(2165,mw1207),(2166,mw1208),(2167,mw1130),(2170,mw1131),(2171,mw1132),(2172,mw1209),(2175,mw1210)]
def wb159q : List (ℤ × Form) := [(mw1200,RowTable.r3802.form),(mw1201,RowTable.r3803.form),(mw1202,RowTable.r3806.form),(mw1203,RowTable.r3807.form),(mw1200,RowTable.r3811.form),(mw1201,RowTable.r3812.form),(mw1202,RowTable.r3815.form),(mw1203,RowTable.r3816.form),(mw1204,RowTable.r3817.form),(mw1205,RowTable.r3819.form),(mw1206,RowTable.r3820.form),(mw1207,RowTable.r3823.form),(mw1208,RowTable.r3824.form),(mw1130,RowTable.r3825.form),(mw1131,RowTable.r3828.form),(mw1132,RowTable.r3829.form),(mw1209,RowTable.r3830.form),(mw1210,RowTable.r3833.form)]
theorem wb159_scan_common : scanOk common rows.toList 0 wb159 wb159q = true := by decide +kernel
theorem wb159_valid_common : valid rows common wb159 = true := (scan_valid_pairs rows common wb159 wb159q wb159_scan_common).1
theorem wb159q_eq : pairs rows wb159 = wb159q := (scan_valid_pairs rows common wb159 wb159q wb159_scan_common).2
def wb160 : Weights := [(2176,mw1130),(2179,mw1131),(2180,mw1132),(2181,mw1209),(2184,mw1210),(2185,mw1211),(2187,mw1212),(2188,mw1213),(2189,mw1214),(2191,mw1215),(2194,mw1098),(2198,mw659),(2200,mw963),(2203,mw659),(2205,mw963),(2206,mw1216),(2207,mw659)]
def wb160q : List (ℤ × Form) := [(mw1130,RowTable.r3834.form),(mw1131,RowTable.r3837.form),(mw1132,RowTable.r3838.form),(mw1209,RowTable.r3839.form),(mw1210,RowTable.r3842.form),(mw1211,RowTable.r3843.form),(mw1212,RowTable.r3845.form),(mw1213,RowTable.r3846.form),(mw1214,RowTable.r3847.form),(mw1215,RowTable.r3849.form),(mw1098,RowTable.r3852.form),(mw659,RowTable.r3856.form),(mw963,RowTable.r3858.form),(mw659,RowTable.r3861.form),(mw963,RowTable.r3863.form),(mw1216,RowTable.r3864.form),(mw659,RowTable.r3865.form)]
theorem wb160_scan_common : scanOk common rows.toList 0 wb160 wb160q = true := by decide +kernel
theorem wb160_valid_common : valid rows common wb160 = true := (scan_valid_pairs rows common wb160 wb160q wb160_scan_common).1
theorem wb160q_eq : pairs rows wb160 = wb160q := (scan_valid_pairs rows common wb160 wb160q wb160_scan_common).2
def wb161 : Weights := [(2209,mw963),(2210,mw1217),(2212,mw1218),(2214,mw1219),(2215,mw1220),(2218,mw654),(2219,mw1217),(2221,mw1218),(2223,mw1219),(2224,mw1220),(2227,mw654),(2228,mw1221),(2229,mw1222),(2231,mw1223),(2232,mw1224),(2235,mw1225)]
def wb161q : List (ℤ × Form) := [(mw963,RowTable.r3867.form),(mw1217,RowTable.r3868.form),(mw1218,RowTable.r3870.form),(mw1219,RowTable.r3872.form),(mw1220,RowTable.r3873.form),(mw654,RowTable.r3876.form),(mw1217,RowTable.r3877.form),(mw1218,RowTable.r3879.form),(mw1219,RowTable.r3881.form),(mw1220,RowTable.r3882.form),(mw654,RowTable.r3885.form),(mw1221,RowTable.r3886.form),(mw1222,RowTable.r3887.form),(mw1223,RowTable.r3889.form),(mw1224,RowTable.r3890.form),(mw1225,RowTable.r3893.form)]
theorem wb161_scan_common : scanOk common rows.toList 0 wb161 wb161q = true := by decide +kernel
theorem wb161_valid_common : valid rows common wb161 = true := (scan_valid_pairs rows common wb161 wb161q wb161_scan_common).1
theorem wb161q_eq : pairs rows wb161 = wb161q := (scan_valid_pairs rows common wb161 wb161q wb161_scan_common).2
def wb162 : Weights := [(2240,mw977),(2241,mw978),(2243,mw979),(2249,mw977),(2250,mw978),(2252,mw979),(2254,mw1226),(2257,mw977),(2258,mw978),(2260,mw979),(2266,mw977),(2267,mw978),(2269,mw979)]
def wb162q : List (ℤ × Form) := [(mw977,RowTable.r3898.form),(mw978,RowTable.r3899.form),(mw979,RowTable.r3901.form),(mw977,RowTable.r3907.form),(mw978,RowTable.r3908.form),(mw979,RowTable.r3910.form),(mw1226,RowTable.r3912.form),(mw977,RowTable.r3915.form),(mw978,RowTable.r3916.form),(mw979,RowTable.r3918.form),(mw977,RowTable.r3924.form),(mw978,RowTable.r3925.form),(mw979,RowTable.r3927.form)]
theorem wb162_scan_common : scanOk common rows.toList 0 wb162 wb162q = true := by decide +kernel
theorem wb162_valid_common : valid rows common wb162 = true := (scan_valid_pairs rows common wb162 wb162q wb162_scan_common).1
theorem wb162q_eq : pairs rows wb162 = wb162q := (scan_valid_pairs rows common wb162 wb162q wb162_scan_common).2
def wb163 : Weights := [(2275,mw977),(2276,mw978),(2278,mw979),(2280,mw1226),(2283,mw977),(2284,mw978),(2286,mw979),(2288,mw1217),(2290,mw1218),(2292,mw1219),(2293,mw1220),(2295,mw654),(2296,mw1217),(2298,mw1218),(2300,mw1219),(2301,mw1220),(2303,mw654)]
def wb163q : List (ℤ × Form) := [(mw977,RowTable.r3933.form),(mw978,RowTable.r3934.form),(mw979,RowTable.r3936.form),(mw1226,RowTable.r3938.form),(mw977,RowTable.r3941.form),(mw978,RowTable.r3942.form),(mw979,RowTable.r3944.form),(mw1217,RowTable.r3946.form),(mw1218,RowTable.r3948.form),(mw1219,RowTable.r3950.form),(mw1220,RowTable.r3951.form),(mw654,RowTable.r3953.form),(mw1217,RowTable.r3954.form),(mw1218,RowTable.r3956.form),(mw1219,RowTable.r3958.form),(mw1220,RowTable.r3959.form),(mw654,RowTable.r3961.form)]
theorem wb163_scan_common : scanOk common rows.toList 0 wb163 wb163q = true := by decide +kernel
theorem wb163_valid_common : valid rows common wb163 = true := (scan_valid_pairs rows common wb163 wb163q wb163_scan_common).1
theorem wb163q_eq : pairs rows wb163 = wb163q := (scan_valid_pairs rows common wb163 wb163q wb163_scan_common).2
def wb164 : Weights := [(2304,mw1221),(2305,mw1222),(2307,mw1223),(2308,mw1224),(2310,mw1225),(2315,mw986),(2316,mw987),(2317,mw988),(2318,mw989),(2323,mw986),(2324,mw987),(2325,mw988),(2326,mw989),(2327,mw1227),(2329,mw1228),(2330,mw1229),(2331,mw1230),(2332,mw1231),(2334,mw939)]
def wb164q : List (ℤ × Form) := [(mw1221,RowTable.r3962.form),(mw1222,RowTable.r3963.form),(mw1223,RowTable.r3965.form),(mw1224,RowTable.r3966.form),(mw1225,RowTable.r3968.form),(mw986,RowTable.r3973.form),(mw987,RowTable.r3974.form),(mw988,RowTable.r3975.form),(mw989,RowTable.r3976.form),(mw986,RowTable.r3981.form),(mw987,RowTable.r3982.form),(mw988,RowTable.r3983.form),(mw989,RowTable.r3984.form),(mw1227,RowTable.r3985.form),(mw1228,RowTable.r3987.form),(mw1229,RowTable.r3988.form),(mw1230,RowTable.r3989.form),(mw1231,RowTable.r3990.form),(mw939,RowTable.r3992.form)]
theorem wb164_scan_common : scanOk common rows.toList 0 wb164 wb164q = true := by decide +kernel
theorem wb164_valid_common : valid rows common wb164 = true := (scan_valid_pairs rows common wb164 wb164q wb164_scan_common).1
theorem wb164q_eq : pairs rows wb164 = wb164q := (scan_valid_pairs rows common wb164 wb164q wb164_scan_common).2
def wb165 : Weights := [(2337,mw1232),(2338,mw1074),(2340,mw1233),(2341,mw1233),(2342,mw939),(2345,mw1232),(2346,mw1074),(2348,mw1233),(2349,mw1233),(2350,mw1227),(2352,mw1228),(2353,mw1229),(2354,mw1230),(2355,mw1231),(2357,mw1234),(2359,mw659),(2363,mw1235),(2365,mw1236),(2366,mw1234)]
def wb165q : List (ℤ × Form) := [(mw1232,RowTable.r3995.form),(mw1074,RowTable.r3996.form),(mw1233,RowTable.r3998.form),(mw1233,RowTable.r3999.form),(mw939,RowTable.r4000.form),(mw1232,RowTable.r4003.form),(mw1074,RowTable.r4004.form),(mw1233,RowTable.r4006.form),(mw1233,RowTable.r4007.form),(mw1227,RowTable.r4008.form),(mw1228,RowTable.r4010.form),(mw1229,RowTable.r4011.form),(mw1230,RowTable.r4012.form),(mw1231,RowTable.r4013.form),(mw1234,RowTable.r4015.form),(mw659,RowTable.r4017.form),(mw1235,RowTable.r4021.form),(mw1236,RowTable.r4023.form),(mw1234,RowTable.r4024.form)]
theorem wb165_scan_common : scanOk common rows.toList 0 wb165 wb165q = true := by decide +kernel
theorem wb165_valid_common : valid rows common wb165 = true := (scan_valid_pairs rows common wb165 wb165q wb165_scan_common).1
theorem wb165q_eq : pairs rows wb165 = wb165q := (scan_valid_pairs rows common wb165 wb165q wb165_scan_common).2
def wb166 : Weights := [(2368,mw659),(2372,mw1235),(2374,mw1236),(2375,mw1237),(2376,mw659),(2380,mw1238),(2382,mw1239),(2385,mw659),(2389,mw963),(2394,mw659),(2398,mw963)]
def wb166q : List (ℤ × Form) := [(mw659,RowTable.r4026.form),(mw1235,RowTable.r4030.form),(mw1236,RowTable.r4032.form),(mw1237,RowTable.r4033.form),(mw659,RowTable.r4034.form),(mw1238,RowTable.r4038.form),(mw1239,RowTable.r4040.form),(mw659,RowTable.r4043.form),(mw963,RowTable.r4047.form),(mw659,RowTable.r4051.form),(mw963,RowTable.r4055.form)]
theorem wb166_scan_common : scanOk common rows.toList 0 wb166 wb166q = true := by decide +kernel
theorem wb166_valid_common : valid rows common wb166 = true := (scan_valid_pairs rows common wb166 wb166q wb166_scan_common).1
theorem wb166q_eq : pairs rows wb166 = wb166q := (scan_valid_pairs rows common wb166 wb166q wb166_scan_common).2
def wb167 : Weights := [(2401,mw1216),(2402,mw659),(2406,mw963),(2411,mw659),(2415,mw963),(2420,mw659),(2424,mw963),(2427,mw1216),(2428,mw659)]
def wb167q : List (ℤ × Form) := [(mw1216,RowTable.r4057.form),(mw659,RowTable.r4058.form),(mw963,RowTable.r4062.form),(mw659,RowTable.r4066.form),(mw963,RowTable.r4070.form),(mw659,RowTable.r4075.form),(mw963,RowTable.r4079.form),(mw1216,RowTable.r4082.form),(mw659,RowTable.r4083.form)]
theorem wb167_scan_common : scanOk common rows.toList 0 wb167 wb167q = true := by decide +kernel
theorem wb167_valid_common : valid rows common wb167 = true := (scan_valid_pairs rows common wb167 wb167q wb167_scan_common).1
theorem wb167q_eq : pairs rows wb167 = wb167q := (scan_valid_pairs rows common wb167 wb167q wb167_scan_common).2
def wb168 : Weights := [(2432,mw963),(2435,mw1240),(2437,mw1241),(2441,mw1242),(2442,mw1242),(2443,mw1240),(2445,mw1241),(2449,mw1242),(2450,mw1242),(2451,mw1237),(2452,mw659),(2456,mw1238),(2457,mw1239),(2460,mw659)]
def wb168q : List (ℤ × Form) := [(mw963,RowTable.r4087.form),(mw1240,RowTable.r4090.form),(mw1241,RowTable.r4092.form),(mw1242,RowTable.r4096.form),(mw1242,RowTable.r4097.form),(mw1240,RowTable.r4098.form),(mw1241,RowTable.r4100.form),(mw1242,RowTable.r4104.form),(mw1242,RowTable.r4105.form),(mw1237,RowTable.r4106.form),(mw659,RowTable.r4107.form),(mw1238,RowTable.r4111.form),(mw1239,RowTable.r4112.form),(mw659,RowTable.r4115.form)]
theorem wb168_scan_common : scanOk common rows.toList 0 wb168 wb168q = true := by decide +kernel
theorem wb168_valid_common : valid rows common wb168 = true := (scan_valid_pairs rows common wb168 wb168q wb168_scan_common).1
theorem wb168q_eq : pairs rows wb168 = wb168q := (scan_valid_pairs rows common wb168 wb168q wb168_scan_common).2
def wb169 : Weights := [(2465,mw963),(2468,mw659),(2473,mw963),(2474,mw1216),(2475,mw659),(2480,mw963),(2484,mw1023),(2485,mw1024),(2487,mw1025),(2492,mw1023),(2493,mw1024),(2495,mw1025)]
def wb169q : List (ℤ × Form) := [(mw963,RowTable.r4120.form),(mw659,RowTable.r4123.form),(mw963,RowTable.r4128.form),(mw1216,RowTable.r4129.form),(mw659,RowTable.r4130.form),(mw963,RowTable.r4135.form),(mw1023,RowTable.r4139.form),(mw1024,RowTable.r4140.form),(mw1025,RowTable.r4142.form),(mw1023,RowTable.r4147.form),(mw1024,RowTable.r4148.form),(mw1025,RowTable.r4150.form)]
theorem wb169_scan_common : scanOk common rows.toList 0 wb169 wb169q = true := by decide +kernel
theorem wb169_valid_common : valid rows common wb169 = true := (scan_valid_pairs rows common wb169 wb169q wb169_scan_common).1
theorem wb169q_eq : pairs rows wb169 = wb169q := (scan_valid_pairs rows common wb169 wb169q wb169_scan_common).2
def wb170 : Weights := [(2497,mw1216),(2499,mw1023),(2500,mw1024),(2502,mw1025),(2504,mw1243),(2508,mw1244),(2509,mw1245),(2511,mw1246),(2512,mw1247),(2513,mw1243),(2517,mw1244),(2518,mw1245),(2520,mw1246),(2521,mw1247),(2522,mw1248),(2523,mw1249),(2525,mw1250),(2526,mw1251)]
def wb170q : List (ℤ × Form) := [(mw1216,RowTable.r4152.form),(mw1023,RowTable.r4154.form),(mw1024,RowTable.r4155.form),(mw1025,RowTable.r4157.form),(mw1243,RowTable.r4159.form),(mw1244,RowTable.r4163.form),(mw1245,RowTable.r4164.form),(mw1246,RowTable.r4166.form),(mw1247,RowTable.r4167.form),(mw1243,RowTable.r4168.form),(mw1244,RowTable.r4172.form),(mw1245,RowTable.r4173.form),(mw1246,RowTable.r4175.form),(mw1247,RowTable.r4176.form),(mw1248,RowTable.r4177.form),(mw1249,RowTable.r4178.form),(mw1250,RowTable.r4180.form),(mw1251,RowTable.r4181.form)]
theorem wb170_scan_common : scanOk common rows.toList 0 wb170 wb170q = true := by decide +kernel
theorem wb170_valid_common : valid rows common wb170 = true := (scan_valid_pairs rows common wb170 wb170q wb170_scan_common).1
theorem wb170q_eq : pairs rows wb170 = wb170q := (scan_valid_pairs rows common wb170 wb170q wb170_scan_common).2
def wb171 : Weights := [(2529,mw1252),(2530,mw1234),(2532,mw659),(2536,mw808),(2538,mw1235),(2539,mw1234),(2541,mw659),(2545,mw808),(2547,mw1235),(2548,mw1253),(2551,mw1054),(2552,mw1055),(2553,mw1254),(2555,mw1255),(2556,mw1234)]
def wb171q : List (ℤ × Form) := [(mw1252,RowTable.r4184.form),(mw1234,RowTable.r4185.form),(mw659,RowTable.r4187.form),(mw808,RowTable.r4191.form),(mw1235,RowTable.r4193.form),(mw1234,RowTable.r4194.form),(mw659,RowTable.r4196.form),(mw808,RowTable.r4200.form),(mw1235,RowTable.r4202.form),(mw1253,RowTable.r4203.form),(mw1054,RowTable.r4206.form),(mw1055,RowTable.r4207.form),(mw1254,RowTable.r4208.form),(mw1255,RowTable.r4210.form),(mw1234,RowTable.r4211.form)]
theorem wb171_scan_common : scanOk common rows.toList 0 wb171 wb171q = true := by decide +kernel
theorem wb171_valid_common : valid rows common wb171 = true := (scan_valid_pairs rows common wb171 wb171q wb171_scan_common).1
theorem wb171q_eq : pairs rows wb171 = wb171q := (scan_valid_pairs rows common wb171 wb171q wb171_scan_common).2
def wb172 : Weights := [(2560,mw831),(2562,mw808),(2563,mw1256),(2564,mw1257),(2565,mw1234),(2569,mw831),(2571,mw808),(2572,mw1256),(2573,mw1257),(2574,mw1248),(2577,mw1258),(2578,mw1251),(2579,mw1259),(2580,mw1260),(2582,mw939),(2583,mw1261),(2586,mw1262),(2587,mw1066),(2590,mw1263),(2591,mw1264)]
def wb172q : List (ℤ × Form) := [(mw831,RowTable.r4215.form),(mw808,RowTable.r4217.form),(mw1256,RowTable.r4218.form),(mw1257,RowTable.r4219.form),(mw1234,RowTable.r4220.form),(mw831,RowTable.r4224.form),(mw808,RowTable.r4226.form),(mw1256,RowTable.r4227.form),(mw1257,RowTable.r4228.form),(mw1248,RowTable.r4229.form),(mw1258,RowTable.r4232.form),(mw1251,RowTable.r4233.form),(mw1259,RowTable.r4234.form),(mw1260,RowTable.r4235.form),(mw939,RowTable.r4237.form),(mw1261,RowTable.r4238.form),(mw1262,RowTable.r4241.form),(mw1066,RowTable.r4242.form),(mw1263,RowTable.r4245.form),(mw1264,RowTable.r4246.form)]
theorem wb172_scan_common : scanOk common rows.toList 0 wb172 wb172q = true := by decide +kernel
theorem wb172_valid_common : valid rows common wb172 = true := (scan_valid_pairs rows common wb172 wb172q wb172_scan_common).1
theorem wb172q_eq : pairs rows wb172 = wb172q := (scan_valid_pairs rows common wb172 wb172q wb172_scan_common).2
def wb173 : Weights := [(2592,mw1265),(2595,mw1266),(2596,mw1267),(2599,mw1268),(2600,mw1248),(2601,mw1249),(2603,mw1250),(2604,mw1251),(2607,mw1252),(2611,mw1200),(2612,mw1201),(2615,mw1202),(2616,mw1203),(2620,mw1200),(2621,mw1201)]
def wb173q : List (ℤ × Form) := [(mw1265,RowTable.r4247.form),(mw1266,RowTable.r4250.form),(mw1267,RowTable.r4251.form),(mw1268,RowTable.r4254.form),(mw1248,RowTable.r4255.form),(mw1249,RowTable.r4256.form),(mw1250,RowTable.r4258.form),(mw1251,RowTable.r4259.form),(mw1252,RowTable.r4262.form),(mw1200,RowTable.r4266.form),(mw1201,RowTable.r4267.form),(mw1202,RowTable.r4270.form),(mw1203,RowTable.r4271.form),(mw1200,RowTable.r4275.form),(mw1201,RowTable.r4276.form)]
theorem wb173_scan_common : scanOk common rows.toList 0 wb173 wb173q = true := by decide +kernel
theorem wb173_valid_common : valid rows common wb173 = true := (scan_valid_pairs rows common wb173 wb173q wb173_scan_common).1
theorem wb173q_eq : pairs rows wb173 = wb173q := (scan_valid_pairs rows common wb173 wb173q wb173_scan_common).2
def wb174 : Weights := [(2624,mw1202),(2625,mw1203),(2626,mw1237),(2628,mw1269),(2629,mw1270),(2632,mw912),(2633,mw1271),(2634,mw939),(2637,mw1232),(2638,mw1074),(2639,mw1272),(2643,mw939),(2646,mw1232),(2647,mw1074),(2648,mw1272),(2652,mw1273),(2654,mw1274),(2655,mw1275)]
def wb174q : List (ℤ × Form) := [(mw1202,RowTable.r4279.form),(mw1203,RowTable.r4280.form),(mw1237,RowTable.r4281.form),(mw1269,RowTable.r4283.form),(mw1270,RowTable.r4284.form),(mw912,RowTable.r4287.form),(mw1271,RowTable.r4288.form),(mw939,RowTable.r4289.form),(mw1232,RowTable.r4292.form),(mw1074,RowTable.r4293.form),(mw1272,RowTable.r4294.form),(mw939,RowTable.r4298.form),(mw1232,RowTable.r4301.form),(mw1074,RowTable.r4302.form),(mw1272,RowTable.r4303.form),(mw1273,RowTable.r4307.form),(mw1274,RowTable.r4309.form),(mw1275,RowTable.r4310.form)]
theorem wb174_scan_common : scanOk common rows.toList 0 wb174 wb174q = true := by decide +kernel
theorem wb174_valid_common : valid rows common wb174 = true := (scan_valid_pairs rows common wb174 wb174q wb174_scan_common).1
theorem wb174q_eq : pairs rows wb174 = wb174q := (scan_valid_pairs rows common wb174 wb174q wb174_scan_common).2
def wb175 : Weights := [(2690,mw1288),(2694,mw1289)]
def wb175q : List (ℤ × Form) := [(mw1288,RowTable.r4337.form),(mw1289,RowTable.r4341.form)]
theorem wb175_scan_common : scanOk common rows.toList 0 wb175 wb175q = true := by decide +kernel
theorem wb175_valid_common : valid rows common wb175 = true := (scan_valid_pairs rows common wb175 wb175q wb175_scan_common).1
theorem wb175q_eq : pairs rows wb175 = wb175q := (scan_valid_pairs rows common wb175 wb175q wb175_scan_common).2
def wb176 : Weights := [(514,mw790),(518,mw791),(520,mw792),(521,mw731),(523,mw793),(524,mw1014),(527,mw794),(528,mw669),(530,mw740),(531,mw669),(532,mw795),(533,mw759),(535,mw796),(537,mw669),(542,mw679)]
def wb176q : List (ℤ × Form) := [(mw790,RowTable.r1159.form),(mw791,RowTable.r1880.form),(mw792,RowTable.r435.form),(mw731,RowTable.r2754.form),(mw793,RowTable.r1089.form),(mw1014,RowTable.r1862.form),(mw794,RowTable.r318.form),(mw669,RowTable.r1289.form),(mw740,RowTable.r2758.form),(mw669,RowTable.r279.form),(mw795,RowTable.r202.form),(mw759,RowTable.r2759.form),(mw796,RowTable.r414.form),(mw669,RowTable.r376.form),(mw679,RowTable.r2763.form)]
theorem wb176_scan_common : scanOk common rows.toList 0 wb176 wb176q = true := by decide +kernel
theorem wb176_valid_common : valid rows common wb176 = true := (scan_valid_pairs rows common wb176 wb176q wb176_scan_common).1
theorem wb176q_eq : pairs rows wb176 = wb176q := (scan_valid_pairs rows common wb176 wb176q wb176_scan_common).2
def wb177 : Weights := [(546,mw654),(548,mw797),(549,mw798),(550,mw1291),(551,mw800),(552,mw654),(553,mw801),(557,mw654),(559,mw730),(562,mw801),(566,mw730),(568,mw802),(569,mw803),(570,mw654),(571,mw699),(572,mw775)]
def wb177q : List (ℤ × Form) := [(mw654,RowTable.r1287.form),(mw797,RowTable.r163.form),(mw798,RowTable.r1.form),(mw1291,RowTable.r1158.form),(mw800,RowTable.r1921.form),(mw654,RowTable.r2764.form),(mw801,RowTable.r23.form),(mw654,RowTable.r2766.form),(mw730,RowTable.r1113.form),(mw801,RowTable.r208.form),(mw730,RowTable.r1310.form),(mw802,RowTable.r1184.form),(mw803,RowTable.r1928.form),(mw654,RowTable.r1336.form),(mw699,RowTable.r2769.form),(mw775,RowTable.r248.form)]
theorem wb177_scan_common : scanOk common rows.toList 0 wb177 wb177q = true := by decide +kernel
theorem wb177_valid_common : valid rows common wb177 = true := (scan_valid_pairs rows common wb177 wb177q wb177_scan_common).1
theorem wb177q_eq : pairs rows wb177 = wb177q := (scan_valid_pairs rows common wb177 wb177q wb177_scan_common).2
def wb178 : Weights := [(675,mw694),(676,mw833),(680,mw834),(681,mw654),(682,mw736),(683,mw835),(685,mw836),(686,mw837),(687,mw838),(688,mw654),(691,mw684),(693,mw839),(699,mw840),(700,mw841),(701,mw825),(702,mw842),(703,mw843)]
def wb178q : List (ℤ × Form) := [(mw694,RowTable.r2043.form),(mw833,RowTable.r2793.form),(mw834,RowTable.r46.form),(mw654,RowTable.r1286.form),(mw736,RowTable.r1999.form),(mw835,RowTable.r1956.form),(mw836,RowTable.r278.form),(mw837,RowTable.r1934.form),(mw838,RowTable.r392.form),(mw654,RowTable.r1185.form),(mw684,RowTable.r198.form),(mw839,RowTable.r2796.form),(mw840,RowTable.r1877.form),(mw841,RowTable.r1993.form),(mw825,RowTable.r1910.form),(mw842,RowTable.r2797.form),(mw843,RowTable.r78.form)]
theorem wb178_scan_common : scanOk common rows.toList 0 wb178 wb178q = true := by decide +kernel
theorem wb178_valid_common : valid rows common wb178 = true := (scan_valid_pairs rows common wb178 wb178q wb178_scan_common).1
theorem wb178q_eq : pairs rows wb178 = wb178q := (scan_valid_pairs rows common wb178 wb178q wb178_scan_common).2
def wb179 : Weights := [(769,mw852),(771,mw853),(772,mw679),(774,mw854),(775,mw676),(777,mw668),(778,mw843),(781,mw1292),(787,mw842),(790,mw768),(791,mw810),(794,mw855),(798,mw676)]
def wb179q : List (ℤ × Form) := [(mw852,RowTable.r1112.form),(mw853,RowTable.r434.form),(mw679,RowTable.r1239.form),(mw854,RowTable.r448.form),(mw676,RowTable.r1838.form),(mw668,RowTable.r1978.form),(mw843,RowTable.r177.form),(mw1292,RowTable.r1278.form),(mw842,RowTable.r2823.form),(mw768,RowTable.r207.form),(mw810,RowTable.r2825.form),(mw855,RowTable.r275.form),(mw676,RowTable.r1839.form)]
theorem wb179_scan_common : scanOk common rows.toList 0 wb179 wb179q = true := by decide +kernel
theorem wb179_valid_common : valid rows common wb179 = true := (scan_valid_pairs rows common wb179 wb179q wb179_scan_common).1
theorem wb179q_eq : pairs rows wb179 = wb179q := (scan_valid_pairs rows common wb179 wb179q wb179_scan_common).2
def wb180 : Weights := [(1026,mw657),(1029,mw812),(1033,mw654),(1034,mw768),(1036,mw799),(1037,mw901),(1038,mw902),(1040,mw903),(1041,mw654),(1042,mw679),(1046,mw904),(1048,mw905),(1049,mw784),(1050,mw679),(1051,mw659),(1052,mw906),(1054,mw907),(1055,mw701)]
def wb180q : List (ℤ × Form) := [(mw657,RowTable.r1920.form),(mw812,RowTable.r1960.form),(mw654,RowTable.r2887.form),(mw768,RowTable.r327.form),(mw799,RowTable.r1154.form),(mw901,RowTable.r1230.form),(mw902,RowTable.r421.form),(mw903,RowTable.r1098.form),(mw654,RowTable.r1288.form),(mw679,RowTable.r2889.form),(mw904,RowTable.r433.form),(mw905,RowTable.r410.form),(mw784,RowTable.r253.form),(mw679,RowTable.r2891.form),(mw659,RowTable.r2892.form),(mw906,RowTable.r447.form),(mw907,RowTable.r1087.form),(mw701,RowTable.r276.form)]
theorem wb180_scan_common : scanOk common rows.toList 0 wb180 wb180q = true := by decide +kernel
theorem wb180_valid_common : valid rows common wb180 = true := (scan_valid_pairs rows common wb180 wb180q wb180_scan_common).1
theorem wb180q_eq : pairs rows wb180 = wb180q := (scan_valid_pairs rows common wb180 wb180q wb180_scan_common).2
def wb181 : Weights := [(1955,mw831),(1957,mw1023),(1959,mw1146),(1960,mw1099),(1961,mw659),(1965,mw963),(1968,mw1148),(1970,mw1149),(1972,mw1150),(1974,mw1151),(1975,mw1152),(1980,mw831),(1982,mw1014),(1983,mw1293)]
def wb181q : List (ℤ × Form) := [(mw831,RowTable.r3613.form),(mw1023,RowTable.r3615.form),(mw1146,RowTable.r3617.form),(mw1099,RowTable.r3618.form),(mw659,RowTable.r3619.form),(mw963,RowTable.r3623.form),(mw1148,RowTable.r3626.form),(mw1149,RowTable.r3628.form),(mw1150,RowTable.r3630.form),(mw1151,RowTable.r3632.form),(mw1152,RowTable.r3633.form),(mw831,RowTable.r3638.form),(mw1014,RowTable.r3640.form),(mw1293,RowTable.r3641.form)]
theorem wb181_scan_common : scanOk common rows.toList 0 wb181 wb181q = true := by decide +kernel
theorem wb181_valid_common : valid rows common wb181 = true := (scan_valid_pairs rows common wb181 wb181q wb181_scan_common).1
theorem wb181q_eq : pairs rows wb181 = wb181q := (scan_valid_pairs rows common wb181 wb181q wb181_scan_common).2
def wb182 : Weights := [(2656,mw1276),(2658,mw1277),(2661,mw1098),(2663,mw917),(2664,mw1278),(2665,mw923),(2666,mw747),(2667,mw1279),(2668,mw1280),(2670,mw1294),(2672,mw1295),(2673,mw1282),(2674,mw1283),(2675,mw665),(2677,mw1284),(2678,mw1285),(2679,mw1286),(2684,mw1287)]
def wb182q : List (ℤ × Form) := [(mw1276,RowTable.r4311.form),(mw1277,RowTable.r4313.form),(mw1098,RowTable.r4316.form),(mw917,RowTable.r4318.form),(mw1278,RowTable.r4319.form),(mw923,RowTable.r4320.form),(mw747,RowTable.r4321.form),(mw1279,RowTable.r4322.form),(mw1280,RowTable.r4323.form),(mw1294,RowTable.r887.form),(mw1295,RowTable.r889.form),(mw1282,RowTable.r4325.form),(mw1283,RowTable.r4326.form),(mw665,RowTable.r4327.form),(mw1284,RowTable.r4329.form),(mw1285,RowTable.r4330.form),(mw1286,RowTable.r4331.form),(mw1287,RowTable.r4334.form)]
theorem wb182_scan_common : scanOk common rows.toList 0 wb182 wb182q = true := by decide +kernel
theorem wb182_valid_common : valid rows common wb182 = true := (scan_valid_pairs rows common wb182 wb182q wb182_scan_common).1
theorem wb182q_eq : pairs rows wb182 = wb182q := (scan_valid_pairs rows common wb182 wb182q wb182_scan_common).2
def wb183 : Weights := [(2807,mw1296),(2808,mw1297)]
def wb183q : List (ℤ × Form) := [(mw1296,RowTable.r1025.form),(mw1297,RowTable.r1026.form)]
theorem wb183_scan_common : scanOk common rows.toList 0 wb183 wb183q = true := by decide +kernel
theorem wb183_valid_common : valid rows common wb183 = true := (scan_valid_pairs rows common wb183 wb183q wb183_scan_common).1
theorem wb183q_eq : pairs rows wb183 = wb183q := (scan_valid_pairs rows common wb183 wb183q wb183_scan_common).2
def wb184 : Weights := [(1,mw0),(4,mw1),(8,mw632),(12,mw2),(14,mw3),(17,mw3),(18,mw4),(20,mw5),(22,mw6),(31,mw7)]
def wb184q : List (ℤ × Form) := [(mw0,RowTable.r183.form),(mw1,RowTable.r2604.form),(mw632,RowTable.r4.form),(mw2,RowTable.r1277.form),(mw3,RowTable.r1160.form),(mw3,RowTable.r1106.form),(mw4,RowTable.r1983.form),(mw5,RowTable.r1979.form),(mw6,RowTable.r1123.form),(mw7,RowTable.r2612.form)]
theorem wb184_scan_common : scanOk common rows.toList 0 wb184 wb184q = true := by decide +kernel
theorem wb184_valid_common : valid rows common wb184 = true := (scan_valid_pairs rows common wb184 wb184q wb184_scan_common).1
theorem wb184q_eq : pairs rows wb184 = wb184q := (scan_valid_pairs rows common wb184 wb184q wb184_scan_common).2
def wb185 : Weights := [(2656,mw627),(2658,mw628),(2661,mw447),(2663,mw266),(2664,mw629),(2665,mw272),(2666,mw95),(2667,mw630),(2668,mw631),(2670,mw1),(2671,mw648),(2672,mw649),(2673,mw635),(2674,mw636),(2675,mw13),(2677,mw637),(2678,mw634),(2679,mw638),(2684,mw639)]
def wb185q : List (ℤ × Form) := [(mw627,RowTable.r4311.form),(mw628,RowTable.r4313.form),(mw447,RowTable.r4316.form),(mw266,RowTable.r4318.form),(mw629,RowTable.r4319.form),(mw272,RowTable.r4320.form),(mw95,RowTable.r4321.form),(mw630,RowTable.r4322.form),(mw631,RowTable.r4323.form),(mw1,RowTable.r887.form),(mw648,RowTable.r4324.form),(mw649,RowTable.r889.form),(mw635,RowTable.r4325.form),(mw636,RowTable.r4326.form),(mw13,RowTable.r4327.form),(mw637,RowTable.r4329.form),(mw634,RowTable.r4330.form),(mw638,RowTable.r4331.form),(mw639,RowTable.r4334.form)]
theorem wb185_scan_common : scanOk common rows.toList 0 wb185 wb185q = true := by decide +kernel
theorem wb185_valid_common : valid rows common wb185 = true := (scan_valid_pairs rows common wb185 wb185q wb185_scan_common).1
theorem wb185q_eq : pairs rows wb185 = wb185q := (scan_valid_pairs rows common wb185 wb185q wb185_scan_common).2
def wb186 : Weights := [(2807,mw632),(2815,mw308)]
def wb186q : List (ℤ × Form) := [(mw632,RowTable.r1025.form),(mw308,RowTable.r1033.form)]
theorem wb186_scan_active5_0 : scanOk active5_0 rows.toList 0 wb186 wb186q = true := by decide +kernel
theorem wb186_valid_active5_0 : valid rows active5_0 wb186 = true := (scan_valid_pairs rows active5_0 wb186 wb186q wb186_scan_active5_0).1
theorem wb186q_eq : pairs rows wb186 = wb186q := (scan_valid_pairs rows active5_0 wb186 wb186q wb186_scan_active5_0).2
theorem wb186_scan_active5_1 : scanOk active5_1 rows.toList 0 wb186 wb186q = true := by decide +kernel
theorem wb186_valid_active5_1 : valid rows active5_1 wb186 = true := (scan_valid_pairs rows active5_1 wb186 wb186q wb186_scan_active5_1).1
def wb187 : Weights := [(2823,mw651)]
def wb187q : List (ℤ × Form) := [(mw651,RowTable.r1041.form)]
theorem wb187_scan_active5_0 : scanOk active5_0 rows.toList 0 wb187 wb187q = true := by decide +kernel
theorem wb187_valid_active5_0 : valid rows active5_0 wb187 = true := (scan_valid_pairs rows active5_0 wb187 wb187q wb187_scan_active5_0).1
theorem wb187q_eq : pairs rows wb187 = wb187q := (scan_valid_pairs rows active5_0 wb187 wb187q wb187_scan_active5_0).2
theorem wb187_scan_active5_1 : scanOk active5_1 rows.toList 0 wb187 wb187q = true := by decide +kernel
theorem wb187_valid_active5_1 : valid rows active5_1 wb187 = true := (scan_valid_pairs rows active5_1 wb187 wb187q wb187_scan_active5_1).1
end j2_I
end ProximityPrize.SubmissionBinaryLower.BetaKernel
