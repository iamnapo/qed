import { parentPort, workerData } from "node:worker_threads";

export type Watch = { end: true } | { forget: number } | { watch: number };

const watched = new Set<number>();

const kill = (pid: number): boolean => {
	try {
		return process.kill(pid, "SIGKILL");
	} catch {
		return false;
	}
};

const end = (): void => {
	for (const pid of [...watched, process.pid]) kill(pid);
};

parentPort?.on("message", (message: Watch) => {
	if ("watch" in message) watched.add(message.watch);
	else if ("forget" in message) watched.delete(message.forget);
	else end();
});
setInterval(() => {
	if (process.ppid !== workerData) end();
}, 500);
