#!/bin/bash
# Read-only observation of the original compiled Lean Replay and kernel functions.
h1053_trace_root=/sys/kernel/tracing
h1053_trace_library=/work/lean-4.36.0-linux/lib/lean/libleanshared.so
h1053_trace_expected=2787556
h1053_trace_events=(replay_enter replay_return kernel_return)

h1053_trace_report() {
    local marker="$1" entered completed kernel_returns pid elapsed
    read -r entered completed kernel_returns < <(awk '
        $2 == "replay_enter" {a=$3}
        $2 == "replay_return" {b=$3}
        $2 == "kernel_return" {c=$3}
        END {if (a=="" || b=="" || c=="") exit 1; print a,b,c}
    ' "$h1053_trace_root/uprobe_profile") || return 1
    pid=$(pgrep -x leanchecker | head -1 || true)
    elapsed=$(( $(date +%s) - h1053_trace_started ))
    printf '%s entered=%s completed=%s kernel_returns=%s expected=%s elapsed_s=%s checker_pid=%s\n' \
        "$marker" "$entered" "$completed" "$kernel_returns" "$h1053_trace_expected" "$elapsed" "${pid:-none}"
    if test "$marker" = H1053_KERNEL_PROGRESS_FINAL; then
        test "$entered" = "$h1053_trace_expected" && test "$completed" = "$h1053_trace_expected" && \
            test "$kernel_returns" = "$h1053_trace_expected"
    fi
}

h1053_trace_start() {
    printf '%s  %s\n%s  %s\n' \
        '2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798' "$(command -v leanchecker)" \
        'e2c403b411497bbc325d0a26bf57ba0132271750bf6d84e32cd61a9db4777252' "$h1053_trace_library" | sha256sum -c -
    mountpoint -q "$h1053_trace_root" || mount -t tracefs tracefs "$h1053_trace_root"
    echo 0 > "$h1053_trace_root/tracing_on"
    printf 'p:h1053/replay_enter %s:0x992ec50\n' "$h1053_trace_library" >> "$h1053_trace_root/uprobe_events"
    printf 'r:h1053/replay_return %s:0x992ec50\n' "$h1053_trace_library" >> "$h1053_trace_root/uprobe_events"
    printf 'r:h1053/kernel_return %s:0x9a34740\n' "$h1053_trace_library" >> "$h1053_trace_root/uprobe_events"
    for event in "${h1053_trace_events[@]}"; do echo 1 > "$h1053_trace_root/events/h1053/$event/enable"; done
    h1053_trace_started=$(date +%s)
    h1053_trace_report H1053_KERNEL_PROGRESS || return 1
    (while sleep 15; do h1053_trace_report H1053_KERNEL_PROGRESS || exit 1; done) &
    h1053_trace_pid=$!
    echo 'H1053_STOCK_TRACE_READY'
}

h1053_trace_finish() {
    local comparator_exit="$1" monitor_exit=0
    kill "$h1053_trace_pid" 2>/dev/null || true
    wait "$h1053_trace_pid" 2>/dev/null || true
    h1053_trace_report H1053_KERNEL_PROGRESS_FINAL || monitor_exit=1
    for event in "${h1053_trace_events[@]}"; do
        echo 0 > "$h1053_trace_root/events/h1053/$event/enable"
        echo "-:h1053/$event" >> "$h1053_trace_root/uprobe_events"
    done
    printf 'H1053_KERNEL_MONITOR_EXIT=%d\n' "$monitor_exit"
    test "$comparator_exit" = 0 && test "$monitor_exit" = 0
}
