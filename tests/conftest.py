import pytest


@pytest.fixture(autouse=True)
def isolate_execution_ledger(tmp_path, monkeypatch):
    """Engines using the default path share a test-local ledger, including across restart."""
    monkeypatch.setattr("semarb.live.universal_executor.DEFAULT_EXECUTION_LEDGER_PATH", tmp_path / "default-execution.sqlite")
