import SemArb.Realization.FundingSpec
import SemArb.Realization.QuoteOrder
import SemArb.Realization.OrderDebit
import SemArb.Realization.CumulativeFees

/-!
# Realization.Funding: Complete Aeneas refinement proofs for `exact::funding::binary_order_debit`
and `exact::fees::eval_cumulative_cap_order_fees`

Barrel module mirroring `SemArb.Realization.Numbers`:
- `SemArb.Realization.FundingSpec`: Canonical named quantities (`quadRawSum`, `alignedDebitSum`,
  `takerRates`), representation/limb/support predicates, `VenueCashOutBounded`, tier coverage,
  PMUS taker/maker interleaving (`pmus_mixed_taker_maker_interleave_bounded`), and precision
  witness (`pmus_ten_at_half_precision`).
- `SemArb.Realization.OrderDebit`: Aeneas WP refinement of `exact::funding::binary_order_debit`
  (`binary_order_debit_sound`, `binary_order_debit_admits_supported`,
  `binary_order_debit_mixed_per_fill_sound`).
- `SemArb.Realization.CumulativeFees`: Aeneas WP refinement of
  `exact::fees::eval_cumulative_cap_order_fees` (`eval_cumulative_cap_order_fees_prefix_bounded`,
  `eval_cumulative_cap_feeds_binary_order_debit`).

Zero `sorryAx`, zero fallbacks, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/
