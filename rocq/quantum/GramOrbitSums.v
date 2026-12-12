(** Instance bridge for GramLimit.orbitSum0 through GramLimit.orbitSum7
    of lean/GororobaMath/CayleyDickson/GramOrbits.lean. Substitute the
    displayed rational values for f at each hexadecimal chord key.
    Read digits most significant first. The empty list encodes zero.
    Each row gives distances, multiplicity, signed numerator, positive
    denominator and signed value in units of the common denominator.
    The equalities clear denominators. The row values remain external
    transfer inputs. Generate with ci/gram_transfer.py --emit-rocq. *)

From Stdlib Require Import Lists.List ZArith.BinIntDef.
Require Import GramOrbitCount.
Import ListNotations.

Definition orbits0 : list Orbit := [
  row [] 1 1%Z 1%Z 1%Z].

Theorem orbit_sum_0 :
  accepted 1%Z 0 orbits0 = true /\
  Z.mul (weighted orbits0) 1%Z = Z.mul 1%Z 1%Z.
Proof. split; vm_compute; reflexivity. Qed.

Definition orbits1 : list Orbit := [
  row [] 1 1%Z 1%Z 1%Z].

Theorem orbit_sum_1 :
  accepted 1%Z 1 orbits1 = true /\
  Z.mul (weighted orbits1) 1%Z = Z.mul 1%Z 1%Z.
Proof. split; vm_compute; reflexivity. Qed.

Definition orbits2 : list Orbit := [
  row [] 2 1%Z 1%Z 1%Z].

Theorem orbit_sum_2 :
  accepted 1%Z 2 orbits2 = true /\
  Z.mul (weighted orbits2) 1%Z = Z.mul 1%Z 2%Z.
Proof. split; vm_compute; reflexivity. Qed.

Definition orbits3 : list Orbit := [
  row [] 5 1%Z 1%Z 1%Z;
  row [3;3;3;3;3;3] 1 0%Z 1%Z 0%Z].

Theorem orbit_sum_3 :
  accepted 1%Z 3 orbits3 = true /\
  Z.mul (weighted orbits3) 1%Z = Z.mul 1%Z 5%Z.
Proof. split; vm_compute; reflexivity. Qed.

Definition orbits4 : list Orbit := [
  row [] 14 1%Z 1%Z 155%Z;
  row [3;3;3;3;3;3] 8 0%Z 1%Z 0%Z;
  row [3;5;3;5;3;5;3;5] 2 23%Z 155%Z 23%Z].

Theorem orbit_sum_4 :
  accepted 155%Z 4 orbits4 = true /\
  Z.mul (weighted orbits4) 155%Z = Z.mul 155%Z 2216%Z.
Proof. split; vm_compute; reflexivity. Qed.

Definition orbits5 : list Orbit := [
  row [] 42 1%Z 1%Z 9765%Z;
  row [3;3;3;3;3;3] 45 0%Z 1%Z 0%Z;
  row [3;5;3;5;3;5;3;5] 20 23%Z 155%Z 1449%Z;
  row [3;3;5;7;7;3;3;5;7;7] 5 0%Z 1%Z 0%Z;
  row [3;7;3;7;3;7;3;7;3;7] 2 (Z.opp 74%Z) 1953%Z (Z.opp 370%Z);
  row [3;5;5;7;5;3;5;5;7;5] 5 74%Z 1953%Z 370%Z;
  row [5;5;5;5;5;5;5;5;5;5] 1 (Z.opp 74%Z) 1953%Z (Z.opp 370%Z)].

Theorem orbit_sum_5 :
  accepted 9765%Z 5 orbits5 = true /\
  Z.mul (weighted orbits5) 1953%Z = Z.mul 9765%Z 87970%Z.
Proof. split; vm_compute; reflexivity. Qed.

Definition orbits6 : list Orbit := [
  row [] 132 1%Z 1%Z 1240155%Z;
  row [3;3;3;3;3;3] 220 0%Z 1%Z 0%Z;
  row [3;5;3;5;3;5;3;5] 132 23%Z 155%Z 184023%Z;
  row [3;3;5;7;7;3;3;5;7;7] 60 0%Z 1%Z 0%Z;
  row [3;7;3;7;3;7;3;7;3;7] 24 (Z.opp 74%Z) 1953%Z (Z.opp 46990%Z);
  row [3;5;5;7;5;3;5;5;7;5] 60 74%Z 1953%Z 46990%Z;
  row [5;5;5;5;5;5;5;5;5;5] 12 (Z.opp 74%Z) 1953%Z (Z.opp 46990%Z);
  row [3;3;3;9;9;9;3;3;3;9;9;9] 6 0%Z 1%Z 0%Z;
  row [3;3;5;9;9;5;3;7;3;9;7;9] 24 0%Z 1%Z 0%Z;
  row [3;9;3;9;3;9;3;9;3;9;3;9] 2 1525%Z 27559%Z 68625%Z;
  row [3;5;7;9;7;3;7;3;9;5;9;5] 12 2078%Z 137795%Z 18702%Z;
  row [3;7;5;9;7;5;3;7;5;9;7;5] 6 1525%Z 27559%Z 68625%Z;
  row [3;7;5;9;5;5;5;7;5;7;7;7] 12 2078%Z 137795%Z 18702%Z;
  row [3;5;5;9;5;5;7;7;3;7;7;9] 12 (Z.opp 2078%Z) 137795%Z (Z.opp 18702%Z);
  row [3;5;7;9;3;5;7;9;3;5;7;9] 4 5798%Z 413385%Z 17394%Z;
  row [5;7;5;7;5;7;5;7;5;7;5;7] 2 5798%Z 413385%Z 17394%Z].

Theorem orbit_sum_6 :
  accepted 1240155%Z 6 orbits6 = true /\
  Z.mul (weighted orbits6) 413385%Z = Z.mul 1240155%Z 63332348%Z.
Proof. split; vm_compute; reflexivity. Qed.

Definition orbits7 : list Orbit := [
  row [] 429 1%Z 1%Z 63247905%Z;
  row [3;3;3;3;3;3] 1001 0%Z 1%Z 0%Z;
  row [3;5;3;5;3;5;3;5] 728 23%Z 155%Z 9385173%Z;
  row [3;3;5;7;7;3;3;5;7;7] 455 0%Z 1%Z 0%Z;
  row [3;7;3;7;3;7;3;7;3;7] 182 (Z.opp 74%Z) 1953%Z (Z.opp 2396490%Z);
  row [3;5;5;7;5;3;5;5;7;5] 455 74%Z 1953%Z 2396490%Z;
  row [5;5;5;5;5;5;5;5;5;5] 91 (Z.opp 74%Z) 1953%Z (Z.opp 2396490%Z);
  row [3;3;3;9;9;9;3;3;3;9;9;9] 84 0%Z 1%Z 0%Z;
  row [3;3;5;9;9;5;3;7;3;9;7;9] 336 0%Z 1%Z 0%Z;
  row [3;9;3;9;3;9;3;9;3;9;3;9] 28 1525%Z 27559%Z 3499875%Z;
  row [3;5;7;9;7;3;7;3;9;5;9;5] 168 2078%Z 137795%Z 953802%Z;
  row [3;7;5;9;7;5;3;7;5;9;7;5] 84 1525%Z 27559%Z 3499875%Z;
  row [3;7;5;9;5;5;5;7;5;7;7;7] 168 2078%Z 137795%Z 953802%Z;
  row [3;5;5;9;5;5;7;7;3;7;7;9] 168 (Z.opp 2078%Z) 137795%Z (Z.opp 953802%Z);
  row [3;5;7;9;3;5;7;9;3;5;7;9] 56 5798%Z 413385%Z 887094%Z;
  row [5;7;5;7;5;7;5;7;5;7;5;7] 28 5798%Z 413385%Z 887094%Z;
  row [3;3;3;11;11;11;5;3;5;3;11;9;11;9] 14 0%Z 1%Z 0%Z;
  row [3;3;3;11;11;11;7;3;3;3;11;11;11;7] 7 0%Z 1%Z 0%Z;
  row [3;3;3;11;11;11;3;5;3;11;3;11;9;11] 14 0%Z 1%Z 0%Z;
  row [3;3;5;11;11;3;5;9;11;3;3;9;11;11] 14 0%Z 1%Z 0%Z;
  row [3;3;5;11;11;7;3;9;3;11;3;11;7;11] 28 0%Z 1%Z 0%Z;
  row [3;3;7;11;11;3;5;5;11;7;3;9;9;11] 14 0%Z 1%Z 0%Z;
  row [3;3;5;11;11;5;5;9;5;3;9;9;11;9] 28 0%Z 1%Z 0%Z;
  row [3;3;5;11;11;5;7;9;3;3;9;11;11;7] 14 0%Z 1%Z 0%Z;
  row [3;3;7;11;11;5;5;5;5;7;9;9;9;9] 14 0%Z 1%Z 0%Z;
  row [3;3;7;11;11;5;7;5;3;7;9;11;9;7] 28 0%Z 1%Z 0%Z;
  row [3;3;7;11;11;7;7;3;3;7;11;11;7;7] 7 0%Z 1%Z 0%Z;
  row [3;5;3;11;5;11;9;5;3;9;3;11;9;11] 14 34319%Z 1405509%Z 1544355%Z;
  row [3;5;3;11;7;11;9;3;5;3;11;7;11;9] 14 34319%Z 1405509%Z 1544355%Z;
  row [3;11;3;11;3;11;3;11;3;11;3;11;3;11] 2 (Z.opp 20834%Z) 602361%Z (Z.opp 2187570%Z);
  row [3;5;9;11;9;3;9;3;11;3;11;5;11;5] 14 14456%Z 3011805%Z 303576%Z;
  row [3;9;3;11;5;11;7;5;3;9;5;11;9;7] 14 (Z.opp 14456%Z) 3011805%Z (Z.opp 303576%Z);
  row [3;9;3;11;5;11;5;5;5;9;5;9;9;9] 14 (Z.opp 239597%Z) 21082635%Z (Z.opp 718791%Z);
  row [3;5;5;11;5;7;9;9;3;9;3;11;7;11] 28 239597%Z 21082635%Z 718791%Z;
  row [3;7;3;11;7;11;7;3;7;3;11;7;11;7] 7 (Z.opp 239597%Z) 21082635%Z (Z.opp 718791%Z);
  row [3;5;7;11;3;7;9;11;3;7;3;11;7;11] 14 (Z.opp 531227%Z) 63247905%Z (Z.opp 531227%Z);
  row [3;5;5;11;7;5;9;9;5;3;9;7;11;9] 28 14456%Z 3011805%Z 303576%Z;
  row [3;5;9;11;3;5;9;11;5;3;9;5;11;9] 14 531227%Z 63247905%Z 531227%Z;
  row [3;9;5;11;5;7;7;9;3;9;5;11;7;7] 14 (Z.opp 25139%Z) 21082635%Z (Z.opp 75417%Z);
  row [3;9;5;11;5;7;5;9;5;9;5;9;7;9] 14 0%Z 1%Z 0%Z;
  row [3;7;5;11;5;7;5;9;7;9;3;9;7;11] 14 239597%Z 21082635%Z 718791%Z;
  row [3;7;5;11;7;5;7;9;7;3;9;7;11;7] 14 239597%Z 21082635%Z 718791%Z;
  row [3;5;7;11;7;3;9;5;11;7;3;7;9;11] 14 (Z.opp 25139%Z) 21082635%Z (Z.opp 75417%Z);
  row [3;7;5;11;7;7;3;9;7;11;3;7;7;11] 14 14456%Z 3011805%Z 303576%Z;
  row [3;5;7;11;9;5;9;5;3;7;9;11;9;5] 14 239597%Z 21082635%Z 718791%Z;
  row [3;7;7;11;9;5;5;5;7;7;9;9;9;5] 14 (Z.opp 14456%Z) 3011805%Z (Z.opp 303576%Z);
  row [3;7;7;11;9;7;5;3;7;7;11;9;7;5] 7 20834%Z 602361%Z 2187570%Z;
  row [3;7;7;11;7;5;7;5;7;7;9;7;9;7] 14 531227%Z 63247905%Z 531227%Z;
  row [3;7;7;11;7;7;7;3;7;7;11;7;7;7] 7 (Z.opp 14456%Z) 3011805%Z (Z.opp 303576%Z);
  row [3;5;7;11;7;5;9;5;5;7;9;7;9;9] 28 25139%Z 21082635%Z 75417%Z;
  row [3;5;7;11;7;7;9;3;5;7;11;7;7;9] 14 25139%Z 21082635%Z 75417%Z;
  row [3;5;9;11;5;5;9;5;5;9;9;5;9;9] 14 (Z.opp 25139%Z) 21082635%Z (Z.opp 75417%Z);
  row [3;5;9;11;5;7;9;3;5;9;11;5;7;9] 7 0%Z 1%Z 0%Z;
  row [5;9;5;9;5;9;5;9;5;9;5;9;5;9] 2 2468%Z 334645%Z 466452%Z;
  row [5;5;7;7;7;9;9;5;5;7;7;7;9;9] 7 (Z.opp 531227%Z) 63247905%Z (Z.opp 531227%Z);
  row [5;5;9;7;5;9;9;5;5;9;7;5;9;9] 7 531227%Z 63247905%Z 531227%Z;
  row [5;7;7;7;7;9;7;5;7;7;7;7;9;7] 7 14456%Z 3011805%Z 303576%Z;
  row [5;7;9;7;5;9;7;5;7;9;7;5;9;7] 7 239597%Z 21082635%Z 718791%Z;
  row [7;7;7;7;7;7;7;7;7;7;7;7;7;7] 1 (Z.opp 20834%Z) 602361%Z (Z.opp 2187570%Z)].

Theorem orbit_sum_7 :
  accepted 63247905%Z 7 orbits7 = true /\
  Z.mul (weighted orbits7) 9035415%Z = Z.mul 63247905%Z 5019681961%Z.
Proof. split; vm_compute; reflexivity. Qed.
