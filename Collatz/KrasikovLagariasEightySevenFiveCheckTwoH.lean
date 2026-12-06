module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightySevenFiveTreeZero
public import Collatz.KrasikovLagariasEightySevenFiveTreeTwo

/-!
# Krasikov–Lagarias `γ = 7/8` (`0.875`) Check Shard `TwoH`

Kernel-verified `klMinCheckSub2` leaf-inequality shard covering `3` depth-3 subtrees
(`p220`, `p221`, `p222`; `64,433` leaves) of `klMinTree875_t2`.
-/

@[expose] public section

private theorem chk_klMinTree875_t2_c1668 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 8 klMinTree875_t2_c1668 = true := rfl

private theorem chk_klMinTree875_t2_c1669 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 737 klMinTree875_t2_c1669 = true := rfl

private theorem chk_klMinTree875_t2_c1670 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1466 klMinTree875_t2_c1670 = true := rfl

private theorem chk_klMinTree875_t2_n1671 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 8 klMinTree875_t2_n1671 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1668 chk_klMinTree875_t2_c1669 chk_klMinTree875_t2_c1670

private theorem chk_klMinTree875_t2_c1672 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 251 klMinTree875_t2_c1672 = true := rfl

private theorem chk_klMinTree875_t2_c1673 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 494 klMinTree875_t2_c1673 = true := rfl

private theorem chk_klMinTree875_t2_n1674 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 8 klMinTree875_t2_n1674 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1671 chk_klMinTree875_t2_c1672 chk_klMinTree875_t2_c1673

private theorem chk_klMinTree875_t2_c1675 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 89 klMinTree875_t2_c1675 = true := rfl

private theorem chk_klMinTree875_t2_c1676 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 332 klMinTree875_t2_c1676 = true := rfl

private theorem chk_klMinTree875_t2_c1677 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1061 klMinTree875_t2_c1677 = true := rfl

private theorem chk_klMinTree875_t2_c1678 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1790 klMinTree875_t2_c1678 = true := rfl

private theorem chk_klMinTree875_t2_n1679 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 332 klMinTree875_t2_n1679 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1676 chk_klMinTree875_t2_c1677 chk_klMinTree875_t2_c1678

private theorem chk_klMinTree875_t2_c1680 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 575 klMinTree875_t2_c1680 = true := rfl

private theorem chk_klMinTree875_t2_n1681 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 89 klMinTree875_t2_n1681 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1675 chk_klMinTree875_t2_n1679 chk_klMinTree875_t2_c1680

private theorem chk_klMinTree875_t2_c1682 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 170 klMinTree875_t2_c1682 = true := rfl

private theorem chk_klMinTree875_t2_c1683 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 413 klMinTree875_t2_c1683 = true := rfl

private theorem chk_klMinTree875_t2_c1684 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 656 klMinTree875_t2_c1684 = true := rfl

private theorem chk_klMinTree875_t2_c1685 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1385 klMinTree875_t2_c1685 = true := rfl

private theorem chk_klMinTree875_t2_c1686 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2114 klMinTree875_t2_c1686 = true := rfl

private theorem chk_klMinTree875_t2_n1687 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 656 klMinTree875_t2_n1687 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1684 chk_klMinTree875_t2_c1685 chk_klMinTree875_t2_c1686

private theorem chk_klMinTree875_t2_n1688 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 170 klMinTree875_t2_n1688 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1682 chk_klMinTree875_t2_c1683 chk_klMinTree875_t2_n1687

private theorem chk_klMinTree875_t2_n1689 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 8 klMinTree875_t2_n1689 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1674 chk_klMinTree875_t2_n1681 chk_klMinTree875_t2_n1688

private theorem chk_klMinTree875_t2_c1690 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 35 klMinTree875_t2_c1690 = true := rfl

private theorem chk_klMinTree875_t2_c1691 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 278 klMinTree875_t2_c1691 = true := rfl

private theorem chk_klMinTree875_t2_c1692 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1007 klMinTree875_t2_c1692 = true := rfl

private theorem chk_klMinTree875_t2_c1693 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1736 klMinTree875_t2_c1693 = true := rfl

private theorem chk_klMinTree875_t2_n1694 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 278 klMinTree875_t2_n1694 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1691 chk_klMinTree875_t2_c1692 chk_klMinTree875_t2_c1693

private theorem chk_klMinTree875_t2_c1695 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 521 klMinTree875_t2_c1695 = true := rfl

private theorem chk_klMinTree875_t2_n1696 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 35 klMinTree875_t2_n1696 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1690 chk_klMinTree875_t2_n1694 chk_klMinTree875_t2_c1695

private theorem chk_klMinTree875_t2_c1697 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 116 klMinTree875_t2_c1697 = true := rfl

private theorem chk_klMinTree875_t2_c1698 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 359 klMinTree875_t2_c1698 = true := rfl

private theorem chk_klMinTree875_t2_c1699 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 602 klMinTree875_t2_c1699 = true := rfl

private theorem chk_klMinTree875_t2_c1700 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1331 klMinTree875_t2_c1700 = true := rfl

private theorem chk_klMinTree875_t2_c1701 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2060 klMinTree875_t2_c1701 = true := rfl

private theorem chk_klMinTree875_t2_n1702 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 602 klMinTree875_t2_n1702 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1699 chk_klMinTree875_t2_c1700 chk_klMinTree875_t2_c1701

private theorem chk_klMinTree875_t2_n1703 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 116 klMinTree875_t2_n1703 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1697 chk_klMinTree875_t2_c1698 chk_klMinTree875_t2_n1702

private theorem chk_klMinTree875_t2_c1704 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 197 klMinTree875_t2_c1704 = true := rfl

private theorem chk_klMinTree875_t2_c1705 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 440 klMinTree875_t2_c1705 = true := rfl

private theorem chk_klMinTree875_t2_c1706 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 683 klMinTree875_t2_c1706 = true := rfl

private theorem chk_klMinTree875_t2_n1707 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 197 klMinTree875_t2_n1707 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1704 chk_klMinTree875_t2_c1705 chk_klMinTree875_t2_c1706

private theorem chk_klMinTree875_t2_n1708 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 35 klMinTree875_t2_n1708 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1696 chk_klMinTree875_t2_n1703 chk_klMinTree875_t2_n1707

private theorem chk_klMinTree875_t2_c1709 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 62 klMinTree875_t2_c1709 = true := rfl

private theorem chk_klMinTree875_t2_c1710 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 791 klMinTree875_t2_c1710 = true := rfl

private theorem chk_klMinTree875_t2_c1711 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1520 klMinTree875_t2_c1711 = true := rfl

private theorem chk_klMinTree875_t2_n1712 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 62 klMinTree875_t2_n1712 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1709 chk_klMinTree875_t2_c1710 chk_klMinTree875_t2_c1711

private theorem chk_klMinTree875_t2_c1713 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 305 klMinTree875_t2_c1713 = true := rfl

private theorem chk_klMinTree875_t2_c1714 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 548 klMinTree875_t2_c1714 = true := rfl

private theorem chk_klMinTree875_t2_n1715 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 62 klMinTree875_t2_n1715 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1712 chk_klMinTree875_t2_c1713 chk_klMinTree875_t2_c1714

private theorem chk_klMinTree875_t2_c1716 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 143 klMinTree875_t2_c1716 = true := rfl

private theorem chk_klMinTree875_t2_c1717 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 872 klMinTree875_t2_c1717 = true := rfl

private theorem chk_klMinTree875_t2_c1718 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1601 klMinTree875_t2_c1718 = true := rfl

private theorem chk_klMinTree875_t2_n1719 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 143 klMinTree875_t2_n1719 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1716 chk_klMinTree875_t2_c1717 chk_klMinTree875_t2_c1718

private theorem chk_klMinTree875_t2_c1720 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 386 klMinTree875_t2_c1720 = true := rfl

private theorem chk_klMinTree875_t2_c1721 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1115 klMinTree875_t2_c1721 = true := rfl

private theorem chk_klMinTree875_t2_c1722 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1844 klMinTree875_t2_c1722 = true := rfl

private theorem chk_klMinTree875_t2_n1723 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 386 klMinTree875_t2_n1723 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1720 chk_klMinTree875_t2_c1721 chk_klMinTree875_t2_c1722

private theorem chk_klMinTree875_t2_c1724 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 629 klMinTree875_t2_c1724 = true := rfl

private theorem chk_klMinTree875_t2_n1725 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 143 klMinTree875_t2_n1725 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1719 chk_klMinTree875_t2_n1723 chk_klMinTree875_t2_c1724

private theorem chk_klMinTree875_t2_c1726 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 224 klMinTree875_t2_c1726 = true := rfl

private theorem chk_klMinTree875_t2_c1727 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 467 klMinTree875_t2_c1727 = true := rfl

private theorem chk_klMinTree875_t2_c1728 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 710 klMinTree875_t2_c1728 = true := rfl

private theorem chk_klMinTree875_t2_n1729 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 224 klMinTree875_t2_n1729 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1726 chk_klMinTree875_t2_c1727 chk_klMinTree875_t2_c1728

private theorem chk_klMinTree875_t2_n1730 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 62 klMinTree875_t2_n1730 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1715 chk_klMinTree875_t2_n1725 chk_klMinTree875_t2_n1729

private theorem chk_klMinTree875_t2_p220 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 8 klMinTree875_t2_p220 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1689 chk_klMinTree875_t2_n1708 chk_klMinTree875_t2_n1730

private theorem chk_klMinTree875_t2_c1731 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 17 klMinTree875_t2_c1731 = true := rfl

private theorem chk_klMinTree875_t2_c1732 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 260 klMinTree875_t2_c1732 = true := rfl

private theorem chk_klMinTree875_t2_c1733 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 989 klMinTree875_t2_c1733 = true := rfl

private theorem chk_klMinTree875_t2_c1734 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1718 klMinTree875_t2_c1734 = true := rfl

private theorem chk_klMinTree875_t2_n1735 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 260 klMinTree875_t2_n1735 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1732 chk_klMinTree875_t2_c1733 chk_klMinTree875_t2_c1734

private theorem chk_klMinTree875_t2_c1736 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 503 klMinTree875_t2_c1736 = true := rfl

private theorem chk_klMinTree875_t2_c1737 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1232 klMinTree875_t2_c1737 = true := rfl

private theorem chk_klMinTree875_t2_c1738 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1961 klMinTree875_t2_c1738 = true := rfl

private theorem chk_klMinTree875_t2_n1739 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 503 klMinTree875_t2_n1739 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1736 chk_klMinTree875_t2_c1737 chk_klMinTree875_t2_c1738

private theorem chk_klMinTree875_t2_n1740 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 17 klMinTree875_t2_n1740 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1731 chk_klMinTree875_t2_n1735 chk_klMinTree875_t2_n1739

private theorem chk_klMinTree875_t2_c1741 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 98 klMinTree875_t2_c1741 = true := rfl

private theorem chk_klMinTree875_t2_c1742 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 827 klMinTree875_t2_c1742 = true := rfl

private theorem chk_klMinTree875_t2_c1743 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1556 klMinTree875_t2_c1743 = true := rfl

private theorem chk_klMinTree875_t2_n1744 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 98 klMinTree875_t2_n1744 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1741 chk_klMinTree875_t2_c1742 chk_klMinTree875_t2_c1743

private theorem chk_klMinTree875_t2_c1745 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 341 klMinTree875_t2_c1745 = true := rfl

private theorem chk_klMinTree875_t2_c1746 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1070 klMinTree875_t2_c1746 = true := rfl

private theorem chk_klMinTree875_t2_c1747 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1799 klMinTree875_t2_c1747 = true := rfl

private theorem chk_klMinTree875_t2_n1748 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 341 klMinTree875_t2_n1748 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1745 chk_klMinTree875_t2_c1746 chk_klMinTree875_t2_c1747

private theorem chk_klMinTree875_t2_c1749 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 584 klMinTree875_t2_c1749 = true := rfl

private theorem chk_klMinTree875_t2_c1750 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1313 klMinTree875_t2_c1750 = true := rfl

private theorem chk_klMinTree875_t2_c1751 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2042 klMinTree875_t2_c1751 = true := rfl

private theorem chk_klMinTree875_t2_n1752 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 584 klMinTree875_t2_n1752 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1749 chk_klMinTree875_t2_c1750 chk_klMinTree875_t2_c1751

private theorem chk_klMinTree875_t2_n1753 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 98 klMinTree875_t2_n1753 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1744 chk_klMinTree875_t2_n1748 chk_klMinTree875_t2_n1752

private theorem chk_klMinTree875_t2_c1754 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 179 klMinTree875_t2_c1754 = true := rfl

private theorem chk_klMinTree875_t2_c1755 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 908 klMinTree875_t2_c1755 = true := rfl

private theorem chk_klMinTree875_t2_c1756 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1637 klMinTree875_t2_c1756 = true := rfl

private theorem chk_klMinTree875_t2_n1757 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 179 klMinTree875_t2_n1757 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1754 chk_klMinTree875_t2_c1755 chk_klMinTree875_t2_c1756

private theorem chk_klMinTree875_t2_c1758 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 422 klMinTree875_t2_c1758 = true := rfl

private theorem chk_klMinTree875_t2_c1759 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1151 klMinTree875_t2_c1759 = true := rfl

private theorem chk_klMinTree875_t2_c1760 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1880 klMinTree875_t2_c1760 = true := rfl

private theorem chk_klMinTree875_t2_n1761 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 422 klMinTree875_t2_n1761 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1758 chk_klMinTree875_t2_c1759 chk_klMinTree875_t2_c1760

private theorem chk_klMinTree875_t2_c1762 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 665 klMinTree875_t2_c1762 = true := rfl

private theorem chk_klMinTree875_t2_c1763 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1394 klMinTree875_t2_c1763 = true := rfl

private theorem chk_klMinTree875_t2_c1764 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2123 klMinTree875_t2_c1764 = true := rfl

private theorem chk_klMinTree875_t2_n1765 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 665 klMinTree875_t2_n1765 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1762 chk_klMinTree875_t2_c1763 chk_klMinTree875_t2_c1764

private theorem chk_klMinTree875_t2_n1766 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 179 klMinTree875_t2_n1766 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1757 chk_klMinTree875_t2_n1761 chk_klMinTree875_t2_n1765

private theorem chk_klMinTree875_t2_n1767 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 17 klMinTree875_t2_n1767 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1740 chk_klMinTree875_t2_n1753 chk_klMinTree875_t2_n1766

private theorem chk_klMinTree875_t2_c1768 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 44 klMinTree875_t2_c1768 = true := rfl

private theorem chk_klMinTree875_t2_c1769 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 773 klMinTree875_t2_c1769 = true := rfl

private theorem chk_klMinTree875_t2_c1770 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1502 klMinTree875_t2_c1770 = true := rfl

private theorem chk_klMinTree875_t2_n1771 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 44 klMinTree875_t2_n1771 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1768 chk_klMinTree875_t2_c1769 chk_klMinTree875_t2_c1770

private theorem chk_klMinTree875_t2_c1772 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 287 klMinTree875_t2_c1772 = true := rfl

private theorem chk_klMinTree875_t2_c1773 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1016 klMinTree875_t2_c1773 = true := rfl

private theorem chk_klMinTree875_t2_c1774 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1745 klMinTree875_t2_c1774 = true := rfl

private theorem chk_klMinTree875_t2_n1775 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 287 klMinTree875_t2_n1775 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1772 chk_klMinTree875_t2_c1773 chk_klMinTree875_t2_c1774

private theorem chk_klMinTree875_t2_c1776 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 530 klMinTree875_t2_c1776 = true := rfl

private theorem chk_klMinTree875_t2_c1777 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1259 klMinTree875_t2_c1777 = true := rfl

private theorem chk_klMinTree875_t2_c1778 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1988 klMinTree875_t2_c1778 = true := rfl

private theorem chk_klMinTree875_t2_n1779 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 530 klMinTree875_t2_n1779 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1776 chk_klMinTree875_t2_c1777 chk_klMinTree875_t2_c1778

private theorem chk_klMinTree875_t2_n1780 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 44 klMinTree875_t2_n1780 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1771 chk_klMinTree875_t2_n1775 chk_klMinTree875_t2_n1779

private theorem chk_klMinTree875_t2_c1781 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 125 klMinTree875_t2_c1781 = true := rfl

private theorem chk_klMinTree875_t2_c1782 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 854 klMinTree875_t2_c1782 = true := rfl

private theorem chk_klMinTree875_t2_c1783 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1583 klMinTree875_t2_c1783 = true := rfl

private theorem chk_klMinTree875_t2_n1784 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 125 klMinTree875_t2_n1784 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1781 chk_klMinTree875_t2_c1782 chk_klMinTree875_t2_c1783

private theorem chk_klMinTree875_t2_c1785 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 368 klMinTree875_t2_c1785 = true := rfl

private theorem chk_klMinTree875_t2_c1786 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1097 klMinTree875_t2_c1786 = true := rfl

private theorem chk_klMinTree875_t2_c1787 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1826 klMinTree875_t2_c1787 = true := rfl

private theorem chk_klMinTree875_t2_n1788 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 368 klMinTree875_t2_n1788 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1785 chk_klMinTree875_t2_c1786 chk_klMinTree875_t2_c1787

private theorem chk_klMinTree875_t2_c1789 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 611 klMinTree875_t2_c1789 = true := rfl

private theorem chk_klMinTree875_t2_c1790 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1340 klMinTree875_t2_c1790 = true := rfl

private theorem chk_klMinTree875_t2_c1791 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2069 klMinTree875_t2_c1791 = true := rfl

private theorem chk_klMinTree875_t2_n1792 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 611 klMinTree875_t2_n1792 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1789 chk_klMinTree875_t2_c1790 chk_klMinTree875_t2_c1791

private theorem chk_klMinTree875_t2_n1793 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 125 klMinTree875_t2_n1793 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1784 chk_klMinTree875_t2_n1788 chk_klMinTree875_t2_n1792

private theorem chk_klMinTree875_t2_c1794 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 206 klMinTree875_t2_c1794 = true := rfl

private theorem chk_klMinTree875_t2_c1795 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 935 klMinTree875_t2_c1795 = true := rfl

private theorem chk_klMinTree875_t2_c1796 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1664 klMinTree875_t2_c1796 = true := rfl

private theorem chk_klMinTree875_t2_n1797 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 206 klMinTree875_t2_n1797 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1794 chk_klMinTree875_t2_c1795 chk_klMinTree875_t2_c1796

private theorem chk_klMinTree875_t2_c1798 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 449 klMinTree875_t2_c1798 = true := rfl

private theorem chk_klMinTree875_t2_c1799 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1178 klMinTree875_t2_c1799 = true := rfl

private theorem chk_klMinTree875_t2_c1800 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1907 klMinTree875_t2_c1800 = true := rfl

private theorem chk_klMinTree875_t2_n1801 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 449 klMinTree875_t2_n1801 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1798 chk_klMinTree875_t2_c1799 chk_klMinTree875_t2_c1800

private theorem chk_klMinTree875_t2_c1802 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 692 klMinTree875_t2_c1802 = true := rfl

private theorem chk_klMinTree875_t2_c1803 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1421 klMinTree875_t2_c1803 = true := rfl

private theorem chk_klMinTree875_t2_c1804 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2150 klMinTree875_t2_c1804 = true := rfl

private theorem chk_klMinTree875_t2_n1805 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 692 klMinTree875_t2_n1805 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1802 chk_klMinTree875_t2_c1803 chk_klMinTree875_t2_c1804

private theorem chk_klMinTree875_t2_n1806 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 206 klMinTree875_t2_n1806 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1797 chk_klMinTree875_t2_n1801 chk_klMinTree875_t2_n1805

private theorem chk_klMinTree875_t2_n1807 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 44 klMinTree875_t2_n1807 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1780 chk_klMinTree875_t2_n1793 chk_klMinTree875_t2_n1806

private theorem chk_klMinTree875_t2_c1808 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 71 klMinTree875_t2_c1808 = true := rfl

private theorem chk_klMinTree875_t2_c1809 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 800 klMinTree875_t2_c1809 = true := rfl

private theorem chk_klMinTree875_t2_c1810 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1529 klMinTree875_t2_c1810 = true := rfl

private theorem chk_klMinTree875_t2_n1811 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 71 klMinTree875_t2_n1811 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1808 chk_klMinTree875_t2_c1809 chk_klMinTree875_t2_c1810

private theorem chk_klMinTree875_t2_c1812 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 314 klMinTree875_t2_c1812 = true := rfl

private theorem chk_klMinTree875_t2_c1813 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1043 klMinTree875_t2_c1813 = true := rfl

private theorem chk_klMinTree875_t2_c1814 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1772 klMinTree875_t2_c1814 = true := rfl

private theorem chk_klMinTree875_t2_n1815 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 314 klMinTree875_t2_n1815 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1812 chk_klMinTree875_t2_c1813 chk_klMinTree875_t2_c1814

private theorem chk_klMinTree875_t2_c1816 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 557 klMinTree875_t2_c1816 = true := rfl

private theorem chk_klMinTree875_t2_c1817 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1286 klMinTree875_t2_c1817 = true := rfl

private theorem chk_klMinTree875_t2_c1818 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2015 klMinTree875_t2_c1818 = true := rfl

private theorem chk_klMinTree875_t2_n1819 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 557 klMinTree875_t2_n1819 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1816 chk_klMinTree875_t2_c1817 chk_klMinTree875_t2_c1818

private theorem chk_klMinTree875_t2_n1820 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 71 klMinTree875_t2_n1820 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1811 chk_klMinTree875_t2_n1815 chk_klMinTree875_t2_n1819

private theorem chk_klMinTree875_t2_c1821 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 152 klMinTree875_t2_c1821 = true := rfl

private theorem chk_klMinTree875_t2_c1822 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 881 klMinTree875_t2_c1822 = true := rfl

private theorem chk_klMinTree875_t2_c1823 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1610 klMinTree875_t2_c1823 = true := rfl

private theorem chk_klMinTree875_t2_n1824 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 152 klMinTree875_t2_n1824 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1821 chk_klMinTree875_t2_c1822 chk_klMinTree875_t2_c1823

private theorem chk_klMinTree875_t2_c1825 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 395 klMinTree875_t2_c1825 = true := rfl

private theorem chk_klMinTree875_t2_c1826 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1124 klMinTree875_t2_c1826 = true := rfl

private theorem chk_klMinTree875_t2_c1827 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1853 klMinTree875_t2_c1827 = true := rfl

private theorem chk_klMinTree875_t2_n1828 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 395 klMinTree875_t2_n1828 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1825 chk_klMinTree875_t2_c1826 chk_klMinTree875_t2_c1827

private theorem chk_klMinTree875_t2_c1829 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 638 klMinTree875_t2_c1829 = true := rfl

private theorem chk_klMinTree875_t2_c1830 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1367 klMinTree875_t2_c1830 = true := rfl

private theorem chk_klMinTree875_t2_c1831 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2096 klMinTree875_t2_c1831 = true := rfl

private theorem chk_klMinTree875_t2_n1832 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 638 klMinTree875_t2_n1832 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1829 chk_klMinTree875_t2_c1830 chk_klMinTree875_t2_c1831

private theorem chk_klMinTree875_t2_n1833 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 152 klMinTree875_t2_n1833 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1824 chk_klMinTree875_t2_n1828 chk_klMinTree875_t2_n1832

private theorem chk_klMinTree875_t2_c1834 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 233 klMinTree875_t2_c1834 = true := rfl

private theorem chk_klMinTree875_t2_c1835 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 962 klMinTree875_t2_c1835 = true := rfl

private theorem chk_klMinTree875_t2_c1836 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1691 klMinTree875_t2_c1836 = true := rfl

private theorem chk_klMinTree875_t2_n1837 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 233 klMinTree875_t2_n1837 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1834 chk_klMinTree875_t2_c1835 chk_klMinTree875_t2_c1836

private theorem chk_klMinTree875_t2_c1838 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 476 klMinTree875_t2_c1838 = true := rfl

private theorem chk_klMinTree875_t2_c1839 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1205 klMinTree875_t2_c1839 = true := rfl

private theorem chk_klMinTree875_t2_c1840 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1934 klMinTree875_t2_c1840 = true := rfl

private theorem chk_klMinTree875_t2_n1841 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 476 klMinTree875_t2_n1841 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1838 chk_klMinTree875_t2_c1839 chk_klMinTree875_t2_c1840

private theorem chk_klMinTree875_t2_c1842 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 719 klMinTree875_t2_c1842 = true := rfl

private theorem chk_klMinTree875_t2_n1843 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 233 klMinTree875_t2_n1843 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1837 chk_klMinTree875_t2_n1841 chk_klMinTree875_t2_c1842

private theorem chk_klMinTree875_t2_n1844 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 71 klMinTree875_t2_n1844 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1820 chk_klMinTree875_t2_n1833 chk_klMinTree875_t2_n1843

private theorem chk_klMinTree875_t2_p221 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 17 klMinTree875_t2_p221 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1767 chk_klMinTree875_t2_n1807 chk_klMinTree875_t2_n1844

private theorem chk_klMinTree875_t2_c1845 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 26 klMinTree875_t2_c1845 = true := rfl

private theorem chk_klMinTree875_t2_c1846 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 755 klMinTree875_t2_c1846 = true := rfl

private theorem chk_klMinTree875_t2_c1847 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1484 klMinTree875_t2_c1847 = true := rfl

private theorem chk_klMinTree875_t2_n1848 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 26 klMinTree875_t2_n1848 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1845 chk_klMinTree875_t2_c1846 chk_klMinTree875_t2_c1847

private theorem chk_klMinTree875_t2_c1849 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 269 klMinTree875_t2_c1849 = true := rfl

private theorem chk_klMinTree875_t2_c1850 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 998 klMinTree875_t2_c1850 = true := rfl

private theorem chk_klMinTree875_t2_c1851 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1727 klMinTree875_t2_c1851 = true := rfl

private theorem chk_klMinTree875_t2_n1852 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 269 klMinTree875_t2_n1852 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1849 chk_klMinTree875_t2_c1850 chk_klMinTree875_t2_c1851

private theorem chk_klMinTree875_t2_c1853 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 512 klMinTree875_t2_c1853 = true := rfl

private theorem chk_klMinTree875_t2_c1854 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1241 klMinTree875_t2_c1854 = true := rfl

private theorem chk_klMinTree875_t2_c1855 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1970 klMinTree875_t2_c1855 = true := rfl

private theorem chk_klMinTree875_t2_n1856 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 512 klMinTree875_t2_n1856 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1853 chk_klMinTree875_t2_c1854 chk_klMinTree875_t2_c1855

private theorem chk_klMinTree875_t2_n1857 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 26 klMinTree875_t2_n1857 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1848 chk_klMinTree875_t2_n1852 chk_klMinTree875_t2_n1856

private theorem chk_klMinTree875_t2_c1858 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 107 klMinTree875_t2_c1858 = true := rfl

private theorem chk_klMinTree875_t2_c1859 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 836 klMinTree875_t2_c1859 = true := rfl

private theorem chk_klMinTree875_t2_c1860 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1565 klMinTree875_t2_c1860 = true := rfl

private theorem chk_klMinTree875_t2_n1861 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 107 klMinTree875_t2_n1861 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1858 chk_klMinTree875_t2_c1859 chk_klMinTree875_t2_c1860

private theorem chk_klMinTree875_t2_c1862 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 350 klMinTree875_t2_c1862 = true := rfl

private theorem chk_klMinTree875_t2_c1863 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1079 klMinTree875_t2_c1863 = true := rfl

private theorem chk_klMinTree875_t2_c1864 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1808 klMinTree875_t2_c1864 = true := rfl

private theorem chk_klMinTree875_t2_n1865 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 350 klMinTree875_t2_n1865 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1862 chk_klMinTree875_t2_c1863 chk_klMinTree875_t2_c1864

private theorem chk_klMinTree875_t2_c1866 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 593 klMinTree875_t2_c1866 = true := rfl

private theorem chk_klMinTree875_t2_n1867 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 107 klMinTree875_t2_n1867 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1861 chk_klMinTree875_t2_n1865 chk_klMinTree875_t2_c1866

private theorem chk_klMinTree875_t2_c1868 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 188 klMinTree875_t2_c1868 = true := rfl

private theorem chk_klMinTree875_t2_c1869 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 917 klMinTree875_t2_c1869 = true := rfl

private theorem chk_klMinTree875_t2_c1870 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1646 klMinTree875_t2_c1870 = true := rfl

private theorem chk_klMinTree875_t2_n1871 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 188 klMinTree875_t2_n1871 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1868 chk_klMinTree875_t2_c1869 chk_klMinTree875_t2_c1870

private theorem chk_klMinTree875_t2_c1872 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 431 klMinTree875_t2_c1872 = true := rfl

private theorem chk_klMinTree875_t2_c1873 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1160 klMinTree875_t2_c1873 = true := rfl

private theorem chk_klMinTree875_t2_c1874 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1889 klMinTree875_t2_c1874 = true := rfl

private theorem chk_klMinTree875_t2_n1875 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 431 klMinTree875_t2_n1875 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1872 chk_klMinTree875_t2_c1873 chk_klMinTree875_t2_c1874

private theorem chk_klMinTree875_t2_c1876 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 674 klMinTree875_t2_c1876 = true := rfl

private theorem chk_klMinTree875_t2_c1877 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1403 klMinTree875_t2_c1877 = true := rfl

private theorem chk_klMinTree875_t2_c1878 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2132 klMinTree875_t2_c1878 = true := rfl

private theorem chk_klMinTree875_t2_n1879 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 674 klMinTree875_t2_n1879 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1876 chk_klMinTree875_t2_c1877 chk_klMinTree875_t2_c1878

private theorem chk_klMinTree875_t2_n1880 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 188 klMinTree875_t2_n1880 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1871 chk_klMinTree875_t2_n1875 chk_klMinTree875_t2_n1879

private theorem chk_klMinTree875_t2_n1881 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 26 klMinTree875_t2_n1881 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1857 chk_klMinTree875_t2_n1867 chk_klMinTree875_t2_n1880

private theorem chk_klMinTree875_t2_c1882 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 53 klMinTree875_t2_c1882 = true := rfl

private theorem chk_klMinTree875_t2_c1883 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 782 klMinTree875_t2_c1883 = true := rfl

private theorem chk_klMinTree875_t2_c1884 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1511 klMinTree875_t2_c1884 = true := rfl

private theorem chk_klMinTree875_t2_n1885 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 53 klMinTree875_t2_n1885 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1882 chk_klMinTree875_t2_c1883 chk_klMinTree875_t2_c1884

private theorem chk_klMinTree875_t2_c1886 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 296 klMinTree875_t2_c1886 = true := rfl

private theorem chk_klMinTree875_t2_c1887 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 539 klMinTree875_t2_c1887 = true := rfl

private theorem chk_klMinTree875_t2_n1888 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 53 klMinTree875_t2_n1888 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1885 chk_klMinTree875_t2_c1886 chk_klMinTree875_t2_c1887

private theorem chk_klMinTree875_t2_c1889 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 134 klMinTree875_t2_c1889 = true := rfl

private theorem chk_klMinTree875_t2_c1890 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 863 klMinTree875_t2_c1890 = true := rfl

private theorem chk_klMinTree875_t2_c1891 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1592 klMinTree875_t2_c1891 = true := rfl

private theorem chk_klMinTree875_t2_n1892 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 134 klMinTree875_t2_n1892 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1889 chk_klMinTree875_t2_c1890 chk_klMinTree875_t2_c1891

private theorem chk_klMinTree875_t2_c1893 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 377 klMinTree875_t2_c1893 = true := rfl

private theorem chk_klMinTree875_t2_c1894 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1106 klMinTree875_t2_c1894 = true := rfl

private theorem chk_klMinTree875_t2_c1895 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1835 klMinTree875_t2_c1895 = true := rfl

private theorem chk_klMinTree875_t2_n1896 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 377 klMinTree875_t2_n1896 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1893 chk_klMinTree875_t2_c1894 chk_klMinTree875_t2_c1895

private theorem chk_klMinTree875_t2_c1897 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 620 klMinTree875_t2_c1897 = true := rfl

private theorem chk_klMinTree875_t2_c1898 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1349 klMinTree875_t2_c1898 = true := rfl

private theorem chk_klMinTree875_t2_c1899 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2078 klMinTree875_t2_c1899 = true := rfl

private theorem chk_klMinTree875_t2_n1900 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 620 klMinTree875_t2_n1900 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1897 chk_klMinTree875_t2_c1898 chk_klMinTree875_t2_c1899

private theorem chk_klMinTree875_t2_n1901 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 134 klMinTree875_t2_n1901 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1892 chk_klMinTree875_t2_n1896 chk_klMinTree875_t2_n1900

private theorem chk_klMinTree875_t2_c1902 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 215 klMinTree875_t2_c1902 = true := rfl

private theorem chk_klMinTree875_t2_c1903 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 944 klMinTree875_t2_c1903 = true := rfl

private theorem chk_klMinTree875_t2_c1904 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1673 klMinTree875_t2_c1904 = true := rfl

private theorem chk_klMinTree875_t2_n1905 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 215 klMinTree875_t2_n1905 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1902 chk_klMinTree875_t2_c1903 chk_klMinTree875_t2_c1904

private theorem chk_klMinTree875_t2_c1906 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 458 klMinTree875_t2_c1906 = true := rfl

private theorem chk_klMinTree875_t2_c1907 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 701 klMinTree875_t2_c1907 = true := rfl

private theorem chk_klMinTree875_t2_n1908 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 215 klMinTree875_t2_n1908 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1905 chk_klMinTree875_t2_c1906 chk_klMinTree875_t2_c1907

private theorem chk_klMinTree875_t2_n1909 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 53 klMinTree875_t2_n1909 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1888 chk_klMinTree875_t2_n1901 chk_klMinTree875_t2_n1908

private theorem chk_klMinTree875_t2_c1910 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 80 klMinTree875_t2_c1910 = true := rfl

private theorem chk_klMinTree875_t2_c1911 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 323 klMinTree875_t2_c1911 = true := rfl

private theorem chk_klMinTree875_t2_c1912 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 566 klMinTree875_t2_c1912 = true := rfl

private theorem chk_klMinTree875_t2_c1913 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1295 klMinTree875_t2_c1913 = true := rfl

private theorem chk_klMinTree875_t2_c1914 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2024 klMinTree875_t2_c1914 = true := rfl

private theorem chk_klMinTree875_t2_n1915 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 566 klMinTree875_t2_n1915 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1912 chk_klMinTree875_t2_c1913 chk_klMinTree875_t2_c1914

private theorem chk_klMinTree875_t2_n1916 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 80 klMinTree875_t2_n1916 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1910 chk_klMinTree875_t2_c1911 chk_klMinTree875_t2_n1915

private theorem chk_klMinTree875_t2_c1917 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 161 klMinTree875_t2_c1917 = true := rfl

private theorem chk_klMinTree875_t2_c1918 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 890 klMinTree875_t2_c1918 = true := rfl

private theorem chk_klMinTree875_t2_c1919 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1619 klMinTree875_t2_c1919 = true := rfl

private theorem chk_klMinTree875_t2_n1920 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 161 klMinTree875_t2_n1920 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1917 chk_klMinTree875_t2_c1918 chk_klMinTree875_t2_c1919

private theorem chk_klMinTree875_t2_c1921 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 404 klMinTree875_t2_c1921 = true := rfl

private theorem chk_klMinTree875_t2_c1922 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1133 klMinTree875_t2_c1922 = true := rfl

private theorem chk_klMinTree875_t2_c1923 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1862 klMinTree875_t2_c1923 = true := rfl

private theorem chk_klMinTree875_t2_n1924 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 404 klMinTree875_t2_n1924 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1921 chk_klMinTree875_t2_c1922 chk_klMinTree875_t2_c1923

private theorem chk_klMinTree875_t2_c1925 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 647 klMinTree875_t2_c1925 = true := rfl

private theorem chk_klMinTree875_t2_c1926 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1376 klMinTree875_t2_c1926 = true := rfl

private theorem chk_klMinTree875_t2_c1927 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2105 klMinTree875_t2_c1927 = true := rfl

private theorem chk_klMinTree875_t2_n1928 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 647 klMinTree875_t2_n1928 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1925 chk_klMinTree875_t2_c1926 chk_klMinTree875_t2_c1927

private theorem chk_klMinTree875_t2_n1929 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 161 klMinTree875_t2_n1929 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1920 chk_klMinTree875_t2_n1924 chk_klMinTree875_t2_n1928

private theorem chk_klMinTree875_t2_c1930 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 242 klMinTree875_t2_c1930 = true := rfl

private theorem chk_klMinTree875_t2_c1931 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 971 klMinTree875_t2_c1931 = true := rfl

private theorem chk_klMinTree875_t2_c1932 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1700 klMinTree875_t2_c1932 = true := rfl

private theorem chk_klMinTree875_t2_n1933 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 242 klMinTree875_t2_n1933 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1930 chk_klMinTree875_t2_c1931 chk_klMinTree875_t2_c1932

private theorem chk_klMinTree875_t2_c1934 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 485 klMinTree875_t2_c1934 = true := rfl

private theorem chk_klMinTree875_t2_c1935 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 728 klMinTree875_t2_c1935 = true := rfl

private theorem chk_klMinTree875_t2_c1936 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1457 klMinTree875_t2_c1936 = true := rfl

private theorem chk_klMinTree875_t2_c1937 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2186 klMinTree875_t2_c1937 = true := rfl

private theorem chk_klMinTree875_t2_n1938 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 728 klMinTree875_t2_n1938 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1935 chk_klMinTree875_t2_c1936 chk_klMinTree875_t2_c1937

private theorem chk_klMinTree875_t2_n1939 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 242 klMinTree875_t2_n1939 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1933 chk_klMinTree875_t2_c1934 chk_klMinTree875_t2_n1938

private theorem chk_klMinTree875_t2_n1940 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 80 klMinTree875_t2_n1940 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1916 chk_klMinTree875_t2_n1929 chk_klMinTree875_t2_n1939

private theorem chk_klMinTree875_t2_p222 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 26 klMinTree875_t2_p222 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1881 chk_klMinTree875_t2_n1909 chk_klMinTree875_t2_n1940

/-- Verified `klMinCheckSub2` certificate shard `TwoH` (`64,433` leaves). -/
theorem klMinTree875_checkTwoH :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 8 klMinTree875_t2_p220 = true ∧
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 17 klMinTree875_t2_p221 = true ∧
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 26 klMinTree875_t2_p222 = true :=
  ⟨chk_klMinTree875_t2_p220, chk_klMinTree875_t2_p221, chk_klMinTree875_t2_p222⟩

end
