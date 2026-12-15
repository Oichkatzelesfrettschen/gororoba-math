(** The recursive upper bound uses one projection and the alternating
    plane decomposition at each level. *)
From Stdlib Require Import Reals Lra Lia List Classical Arith.
Require Import CdTowerReal CdAnnihilatorSymmetryReal GramTurn NearbyFrames NearbyAxis
  NearbyRotation KernelTests FrameKernel KernelParity TowerNullity.
Open Scope R_scope.

Definition bound k n := forall a, a <> zero k ->
  exists l, separates k a l /\ (length l <= n)%nat.

Lemma projection_tests k (a b : cd k) n : (exists ts : list (cd k), (length ts <= n)%nat /\
    forall x, mul k a x = zero k -> mul k b x = zero k ->
      (forall t, In t ts -> dot k x t = 0) -> x = zero k) -> (a,b) <> zero (S k) ->
  exists l, separates (S k) (a,b) l /\ (length l + 1 <= n + 2^k)%nat.
Proof.
  intros upper ne.
  destruct upper as [ts [len h]].
  exists (map (fun t => (t,zero k)) ts ++ map (fun t => (zero k,t)) (imaginary_tests k)).
  split.
  2: rewrite length_app, !length_map; pose proof (imaginary_count k); lia.
  intros [x y] p d. destruct (kernel_pure k a b x y ne p) as [_ hy].
  assert (z : y = zero k).
  { apply imaginary_detect; [exact hy|]. intros t i.
    assert (e := d (zero k,t) (in_or_app _ _ _ (or_intror (in_map (fun t => (zero k,t)) _ _ i)))).
    cbn [dot fst snd] in e. rewrite dot_zero_r in e. lra. }
  subst y. cbn [mul fst snd zero] in p.
  rewrite conj_zero, mul_zero_l, scale_zero, mul_zero_l in p.
  injection p as ha hb.
  replace (add k (mul k a x) (zero k)) with (mul k a x) in ha by vec.
  replace (add k (zero k) (mul k b (conjugate k x))) with
    (mul k b (conjugate k x)) in hb by vec.
  pose proof (conj_right_zero k _ _ hb) as e. rewrite conj_conj in e.
  assert (f : x = zero k).
  { apply h; [exact ha|exact e|]. intros t i.
    specialize (d (t,zero k)). apply in_map with (f := fun a => (a,zero k)) in i.
    specialize (d (in_or_app _ _ _ (or_introl i))).
    cbn [dot fst snd] in d. rewrite dot_zero_l in d. lra. }
  now subst x.
Qed.

Lemma projection k (a b : cd k) n : bound k n -> (a,b) <> zero (S k) ->
  exists l, separates (S k) (a,b) l /\ (length l + 1 <= n + 2^k)%nat.
Proof.
  intros upper ne.
  assert (aux : exists ts : list (cd k), (length ts <= n)%nat /\
    forall x, mul k a x = zero k -> mul k b x = zero k ->
      (forall t, In t ts -> dot k x t = 0) -> x = zero k).
  { destruct (classic (a = zero k)) as [z|nz].
    - assert (nb : b <> zero k) by (intro e; apply ne; now rewrite z,e).
      destruct (upper b nb) as [l [d c]]. exists l. split; [exact c|].
      intros x _ h. now apply d.
    - destruct (upper a nz) as [l [d c]]. exists l. split; [exact c|].
      intros x h _. now apply d. }
  exact (projection_tests _ _ _ _ aux ne).
Qed.

Lemma kernel_size k (a b : cd k) : (a,b) <> zero (S k) ->
  exists n, nullity (S k) (a,b) n /\ (n = 0%nat \/ exists r, (2^(S k) = n + 4*r)%nat).
Proof.
  intro ne. destruct (classic (exists y, y <> zero (S k) /\ mul (S k) (a,b) y = zero (S k)))
    as [[y [ny h]]|e].
  - destruct (lemma_9_5 k _ _ h ny) as [u v]. rewrite dot_one_r in u. rewrite dot_i_unit in v.
    destruct (kernel_codimension k a b u v) as [n [r [j d]]].
    exists n. split; [exact j|right; now exists r].
  - exists 0%nat. split; [|now left]. split; [|intros; lia].
    exists nil. split; [|reflexivity]. intros y p _. apply NNPP.
    intro ny. apply e. now exists y.
Qed.

Fixpoint top (m : nat) : nat :=
  match m with O => 4%nat | S n => (top n + 2^(S (n+3)) - 4)%nat end.

Lemma top_info m : (top m + 12 + 4*m = 2^(S (m+3)))%nat /\
  exists r, (top m = 4 + 4*r)%nat.
Proof.
  induction m as [|n [e [r h]]]; [split; [reflexivity|now exists 0%nat]|].
  change ((top n + 2^(S (n+3)) - 4 + 12 + 4*S n = 2 * 2^(S (n+3)))%nat /\ exists s, (top (S n) = 4 + 4*s)%nat).
  split; [lia|]. exists (2*r+3+n)%nat. cbn [top]. lia.
Qed.

Theorem upper m : bound (S (m+3)) (top m).
Proof.
  induction m as [|n ih]; [exact four_bound|].
  change (bound (S (S (n+3))) (top (S n))). intros [a b] ne.
  destruct (projection _ _ _ _ ih ne) as [l [h d]].
  destruct (kernel_size _ a b ne) as [j [[[ts [g e]] low] mod4]].
  exists ts. split; [exact g|]. specialize (low l h).
  destruct (top_info n) as [u [r t]].
  change (length ts <= top n + 2^(S (n+3)) - 4)%nat.
  destruct mod4 as [z|[s z]]; [lia|].
  change (2 * 2^(S (n+3)) = j + 4*s)%nat in z. lia.
Qed.

Definition perp k (a x : cd (S k)) :=
  (((True /\ dot (S k) x (one (S k)) = 0) /\ dot (S k) x (i_unit k) = 0) /\
    dot (S k) x a = 0) /\ dot (S k) x (rotate k a) = 0.

Lemma rotation_skew k x y :
  dot (S k) (rotate k x) y = - dot (S k) x (rotate k y).
Proof.
  destruct x as [p q], y as [r s]. cbn [rotate dot fst snd].
  rewrite dot_scale_l, dot_scale_r. ring.
Qed.

Lemma perp_rank k (a : cd (S k)) : re k (fst a) = 0 -> re k (snd a) = 0 ->
  a <> zero (S k) -> rank_exact (S k) (perp k a) (2^(S k)-4).
Proof.
  intros ha hb ne.
  assert (h : (4 <= 2^(S k))%nat).
  { destruct k as [|k].
    - destruct a as [p q]. apply False_ind,ne.
      change (p = 0) in ha. change (q = 0) in hb. now subst.
    - replace (2 ^ S (S k))%nat with (4 * 2^k)%nat by (cbn; lia).
      pose proof (Nat.pow_nonzero 2 k ltac:(lia)). lia. }
  pose proof (dot_self_pos _ _ ne) as pos.
  assert (l : linear (S k) (fun _ => True)) by (unfold linear; auto).
  unfold perp. eapply rank_cut with (u := rotate k a).
  - repeat apply linear_cut. exact l.
  - eapply rank_cut with (u := a).
    + repeat apply linear_cut. exact l.
    + eapply rank_cut with (u := i_unit k).
      * now apply linear_cut.
      * eapply rank_cut with (u := one (S k)); [exact l| |exact I|].
        -- replace (S (S (S (S (2^S k - 4))))) with (2^(S k))%nat by lia. apply full_rank.
        -- rewrite dot_one_r, re_one. lra.
      * split; [exact I|]. rewrite dot_one_r. apply re_zero.
      * rewrite dot_i_unit. change (re k (one k) <> 0). rewrite re_one. lra.
    + repeat split; [rewrite dot_one_r; exact ha|now rewrite dot_i_unit].
    + lra.
  - repeat split.
    + rewrite dot_one_r. exact hb.
    + rewrite dot_i_unit. change (re k (scale k (-1) (fst a)) = 0). rewrite re_scale,ha. ring.
    + pose proof (rotation_skew k a a) as g. rewrite (dot_comm _ a (rotate k a)) in g. lra.
  - rewrite rotate_dot. lra.
Qed.

Lemma kernel_perp k (a x : cd (S k)) : a <> zero (S k) ->
  mul (S k) a x = zero (S k) -> perp k a x.
Proof.
  intros ne h. destruct (annihilator_orthogonal _ _ _ ne h) as [f g].
  unfold perp. repeat split; try assumption.
  - rewrite <- (mul_one_r (S k) a) at 1.
    rewrite dot_comm, adjoint_l, (conj_left_zero _ _ _ h),dot_zero_r. reflexivity.
  - destruct a as [p q].
    destruct (classic (x = zero (S k))) as [->|nz]; [apply dot_zero_l|].
    destruct (kernel_pure k (fst x) (snd x) p q) as [hp hq].
    + destruct x. exact nz.
    + destruct x. exact (kernel_swap _ _ _ h).
    + assert (r : rotate k (p,q) = turn_i k (p,q)).
      { rewrite turn_pair, (imaginary_conj _ _ hp), (imaginary_conj _ _ hq).
        unfold rotate. cbn [snd fst]. apply (f_equal2 (@pair (cd k) (cd k))); vec. }
      rewrite r. unfold turn_i. rewrite dot_comm, adjoint_r.
      pose proof (conj_right_zero _ _ _ (kernel_swap _ _ _ h)) as e. rewrite e,dot_zero_r. reflexivity.
Qed.

Lemma rotate_sq k a : rotate k (rotate k a) = scale (S k) (-1) a.
Proof. reflexivity. Qed.

Lemma graph_summand k (a x : cd (S k)) e :
  re k (fst a) = 0 -> re k (snd a) = 0 -> perp k a x ->
  (e = 1 \/ e = -1) -> (e = 1 \/ mul (S k) a x = zero (S k)) ->
  mul (S (S k)) (a,rotate k a) (x,scale (S k) (-e) (rotate k x)) = zero (S (S k)).
Proof.
  intros p q [[[[_ f] g] h] i] sign hx.
  rewrite dot_one_r in f. rewrite dot_i_unit in g.
  assert (u : re k (fst (rotate k a)) = 0) by exact q.
  assert (v : re k (snd (rotate k a)) = 0).
  { unfold rotate. cbn [snd]. rewrite re_scale,p. ring. }
  assert (j : dot (S k) (rotate k (rotate k a)) x = 0).
  { rewrite rotate_sq, dot_scale_l, dot_comm, h. ring. }
  assert (m : mul (S k) (add (S k) a (scale (S k) e (rotate k (rotate k a)))) x = zero (S k)).
  { rewrite rotate_sq, mul_add_l, !mul_scale_l. destruct hx as [->|z]; [vec|rewrite z; vec]. }
  rewrite dot_comm in h,i.
  assert (aux : forall b : cd (S k), re k (fst b) = 0 -> re k (snd b) = 0 ->
    dot (S k) b x = 0 -> dot (S k) (rotate k b) x = 0 ->
    mul (S k) (add (S k) a (scale (S k) e (rotate k b))) x = zero (S k) ->
    mul (S (S k)) (a,b) (x,scale (S k) (-e) (rotate k x)) = zero (S (S k))).
  { intros [r s] ur vs j1 j2 d. destruct a as [p1 q1], x as [w z].
    exact (graph_product k p1 q1 r s w z e sign p q ur vs f g h i j1 j2 d). }
  exact (aux _ u v i j m).
Qed.

Definition combine k (x y : cd (S k)) :=
  add (S (S k)) (x,scale (S k) 1 (rotate k x)) (y,scale (S k) (-1) (rotate k y)).

Definition dual k (t : cd (S (S k))) : cd (S (S k)) :=
  (add (S k) (fst t) (scale (S k) (-1) (rotate k (snd t))),
   add (S k) (fst t) (rotate k (snd t))).

Lemma combine_dot k x y t :
  dot (S (S k)) (combine k x y) t = dot (S (S k)) (x,y) (dual k t).
Proof.
  destruct t as [u v]. unfold combine,dual. rewrite dot_add_l.
  change (dot (S k) x u + dot (S k) (scale (S k) 1 (rotate k x)) v +
    (dot (S k) y u + dot (S k) (scale (S k) (-1) (rotate k y)) v) =
    dot (S k) x (add (S k) u (scale (S k) (-1) (rotate k v))) +
    dot (S k) y (add (S k) u (rotate k v))).
  rewrite !dot_add_r, !dot_scale_l, dot_scale_r,
    (rotation_skew k x v), (rotation_skew k y v). ring.
Qed.

Theorem signed_lower k (a : cd (S k)) n :
  re k (fst a) = 0 -> re k (snd a) = 0 -> a <> zero (S k) ->
  nullity (S k) a n ->
  forall ts, separates (S (S k)) (a,rotate k a) ts ->
    (n + (2^(S k)-4) <= length ts)%nat.
Proof.
  intros p q ne d ts h.
  assert (l : linear (S k) (perp k a)).
  { repeat apply linear_cut. unfold linear. auto. }
  assert (z : perp k a (zero (S k))) by (unfold perp; repeat split; apply dot_zero_l).
  pose proof (sum_lower (S k) _ _ _ _ (kernel_linear _ a) l (mul_zero_r _ _) z d
    (perp_rank k a p q ne) (map (dual k) ts)) as e.
  rewrite length_map in e. apply e. intros [x y] [hx hy] t.
  assert (hx' : mul (S k) a x = zero (S k)) by exact hx.
  pose proof (graph_summand k a x (-1) p q (kernel_perp k a x ne hx')
    (or_intror eq_refl) (or_intror hx')) as f.
  replace (- -1) with 1 in f by ring.
  pose proof (graph_summand k a y 1 p q hy (or_introl eq_refl) (or_introl eq_refl)) as g.
  assert (j : combine k x y = zero (S (S k))).
  { apply h.
    - unfold combine. rewrite mul_add_r, f.
      apply eq_trans with (add (S (S k)) (zero (S (S k))) (zero (S (S k))));
        [apply f_equal; exact g|vec].
    - intros r i. rewrite combine_dot. apply t. now apply in_map. }
  destruct (graph_zero k x y j) as [-> ->]. reflexivity.
Qed.

Lemma reflect_lower k (a b : cd k) n :
  (forall ts, separates (S k) (a,b) ts -> (n <= length ts)%nat) ->
  forall ts, separates (S k) (a,scale k (-1) b) ts -> (n <= length ts)%nat.
Proof.
  intros low ts h. set (r := fun t : cd (S k) => ((fst t,scale k (-1) (snd t)) : cd (S k))).
  rewrite <- (length_map r ts). apply low. intros [x y] p d.
  assert (j : (x,scale k (-1) y) = zero (S k)).
  { apply h.
    - cbn [mul fst snd zero] in p |- *. injection p as u v.
      rewrite conj_scale, !mul_scale_l, mul_scale_r.
      apply (f_equal2 (@pair (cd k) (cd k))); apply ext; intros i _;
        apply (f_equal (fun z => coord k z i)) in u,v;
        cbn beta in u,v; autorewrite with coord in u,v |- *; lra.
    - intros [u v] i. pose proof (d _ (in_map r _ _ i)) as t.
      unfold r in t. cbn [dot fst snd] in t |- *.
      rewrite dot_scale_r in t. rewrite dot_scale_l. exact t. }
  cbn [zero] in j |- *. injection j as u v. rewrite u.
  apply (f_equal2 (@pair (cd k) (cd k))); [reflexivity|].
  apply ext. intros i _. apply (f_equal (fun z => coord k z i)) in v.
  cbn beta in v. autorewrite with coord in v |- *. lra.
Qed.

Theorem signed_rank k (a b : cd (S k)) n :
  a <> zero (S k) -> re k (fst a) = 0 -> re k (snd a) = 0 ->
  nullity (S k) a n -> (b = rotate k a \/ b = scale (S k) (-1) (rotate k a)) ->
  nullity (S (S k)) (a,b) (n + (2^(S k)-4)).
Proof.
  intros ne p q h sign.
  assert (low : forall ts, separates (S (S k)) (a,b) ts ->
      (n + (2^(S k)-4) <= length ts)%nat).
  { destruct sign as [->| ->]; [|apply reflect_lower]; now apply signed_lower. }
  assert (nz : (a,b) <> zero (S (S k))) by (intro e; apply ne; exact (f_equal fst e)).
  destruct (kernel_size _ a b nz) as [m [[[ts [d len]] lower] parity]].
  destruct h as [[l [dl el]] nl].
  assert (aux : exists us : list (cd (S k)), (length us <= n)%nat /\
    forall x, mul (S k) a x = zero (S k) -> mul (S k) b x = zero (S k) ->
      (forall t, In t us -> dot (S k) x t = 0) -> x = zero (S k)).
  { exists l. split; [lia|]. intros x u _. now apply dl. }
  destruct (projection_tests _ _ _ _ aux nz) as [r [dr er]].
  specialize (lower r dr).
  assert (modn : exists j, (2^(S k) = n + 4*j)%nat).
  { destruct a as [x y]. destruct (kernel_codimension k x y p q)
      as [v [j [[[s [g c]] nv] e]]].
    specialize (nl s g). specialize (nv l dl). exists j. lia. }
  destruct modn as [j ej].
  split; [|exact low]. specialize (low ts d).
  exists ts. split; [exact d|].
  destruct parity as [e|[i e]]; [lia|].
  change (2*2^(S k) = m+4*i)%nat in e. lia.
Qed.

Theorem maximal_step m (a b : cd (S (m+3))) :
  (a,b) <> zero (S (S (m+3))) ->
  (nullity (S (S (m+3))) (a,b) (top (S m)) <->
   a <> zero (S (m+3)) /\ nullity (S (m+3)) a (top m) /\
    (b = rotate (m+3) a \/ b = scale (S (m+3)) (-1) (rotate (m+3) a))).
Proof.
  intro ne. destruct (top_info m) as [eq [j tj]].
  assert (t : top (S m) = (top m + (2^(S (m+3))-4))%nat).
  { change ((top m + 2^(S (m+3)) - 4)%nat = (top m + (2^(S (m+3))-4))%nat). lia. }
  assert (pure : forall x, x <> zero (S (m+3)) -> nullity (S (m+3)) x (top m) ->
    re (m+3) (fst x) = 0 /\ re (m+3) (snd x) = 0).
  { intros x nx d. rewrite tj in d.
    destruct (rank_positive _ _ _ d) as [v [h nv]].
    destruct (lemma_9_5 _ _ _ h nv) as [f g]. rewrite dot_one_r in f.
    rewrite dot_i_unit in g. exact (conj f g). }
  split.
  - intros [[ts [det len]] low].
    pose proof (large_signed _ a b _ _ ne low (upper m) ltac:(lia) ltac:(lia)) as sign.
    assert (na : a <> zero (S (m+3))).
    { intro e. apply ne. subst a.
      assert (z : rotate (m+3) (zero (S (m+3))) = zero (S (m+3))).
      { unfold rotate. cbn [zero fst snd]. rewrite scale_zero. reflexivity. }
      rewrite z,scale_zero in sign. destruct sign as [->| ->]; reflexivity. }
    split; [exact na|]. split; [|exact sign].
    destruct (common_vector _ a b ne (fun l h => Nat.le_trans (2^(S (m+3))) (top (S m)) (length l) ltac:(lia) (low l h)))
      as [v [nv [h _]]].
    destruct (lemma_9_5 _ _ _ h nv) as [f g]. rewrite dot_one_r in f. rewrite dot_i_unit in g.
    destruct a as [x y].
    destruct (kernel_codimension _ x y f g) as [n [r [d _]]].
    destruct (signed_rank _ (x,y) b n na f g d sign) as [[l [u e]] p].
    specialize (low l u). specialize (p ts det).
    replace (top m) with n by lia. exact d.
  - intros [na [d sign]]. destruct (pure a na d) as [p q].
    rewrite t. exact (signed_rank _ a b _ na p q d sign).
Qed.
